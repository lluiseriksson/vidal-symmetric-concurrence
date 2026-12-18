"""Audit LaTeX manuscript parity against computational outputs, checksums, and branding rules.

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import sys
from decimal import Decimal

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "main.tex")
HP_JSON = os.path.join(ROOT, "verify", "hp_results.json")


def sha256_file(rel_path: str) -> str:
    h = hashlib.sha256()
    with open(os.path.join(ROOT, rel_path), "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_latex_table_rows(tex: str, label: str) -> list[list[str]]:
    """Extract actual data rows between \\midrule and \\bottomrule for the table with \\label{label}."""
    m_lbl = re.search(r"\\label\{" + re.escape(label) + r"\}", tex)
    if not m_lbl:
        raise AssertionError(f"Table label {label!r} not found in main.tex")
    sub = tex[m_lbl.start():]
    m_end = re.search(r"\\end\{table\}", sub)
    if not m_end:
        raise AssertionError(f"Table {label!r} has no \\end{{table}}")
    block = sub[:m_end.start()]
    m_mid = re.search(r"\\midrule(.*?)\\bottomrule", block, flags=re.S)
    if not m_mid:
        raise AssertionError(f"Table {label!r} missing \\midrule...\\bottomrule")
    body = m_mid.group(1).strip()
    rows: list[list[str]] = []
    for raw_line in body.split(r"\\"):
        line = raw_line.strip()
        if not line:
            continue
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def clean_num(cell: str) -> Decimal:
    s = cell.strip()
    s = s.replace("$", "").replace("+", "").strip()
    return Decimal(s)


def check_benchmarks_table(tex: str, hp: dict) -> None:
    rows = parse_latex_table_rows(tex, "tab:benchmarks")
    assert len(rows) == 5, f"Expected 5 benchmark rows in tab:benchmarks, got {len(rows)}"
    by_id = {r[0]: r for r in rows}
    bench = hp["benchmarks"]

    expected = [
        ("B1", bench["B1_classI_entangled"]["C_exact"], bench["B1_classI_entangled"]["C_nstar"]),
        ("B2", bench["B2_classI_separable_unclipped"]["signed_C"], bench["B2_classI_separable_unclipped"]["C_nstar"]),
        ("B3", bench["B3_classII_jordan"]["C_opt"], bench["B3_classII_jordan"]["C_opt"]),
        ("B4", bench["B4_classIII_pure_pi6"]["C_exact"], bench["B4_classIII_pure_pi6"]["C_endpoint"]),
        ("B5", bench["B5_classV_filtered_I3"]["signed_C_const"], bench["B5_classV_filtered_I3"]["signed_C_const"]),
    ]
    for bid, exp_signed, exp_eval in expected:
        assert bid in by_id, f"Missing row {bid} in tab:benchmarks"
        row = by_id[bid]
        got_signed = clean_num(row[2])
        got_eval = clean_num(row[3])
        ref_signed = Decimal(exp_signed)
        ref_eval = Decimal(exp_eval)
        assert abs(got_signed - ref_signed) <= Decimal("1e-19"), (
            f"{bid} signed mismatch: tex={got_signed} vs json={ref_signed}"
        )
        assert abs(got_eval - ref_eval) <= Decimal("1e-19"), (
            f"{bid} eval mismatch: tex={got_eval} vs json={ref_eval}"
        )
    print(f"BENCHMARK_TABLE_PARITY_OK ({len(expected)} rows verified against hp_results.json)")


def check_checksums_table(tex: str) -> None:
    rows = parse_latex_table_rows(tex, "tab:checksums")
    checked = 0
    for row in rows:
        if len(row) < 2:
            continue
        m_path = re.search(r"\\texttt\{([^}]+)\}", row[0])
        m_sha = re.search(r"\\texttt\{([0-9a-f]{64})\}", row[1])
        if not m_path or not m_sha:
            continue
        rel = m_path.group(1).replace(r"\_", "_")
        expected_sha = m_sha.group(1)
        if rel == "verify/check_tex_parity.py":
            # verify self hash too
            pass
        actual_sha = sha256_file(rel)
        assert actual_sha == expected_sha, (
            f"SHA-256 mismatch for {rel}: tex={expected_sha} vs actual={actual_sha}"
        )
        checked += 1
    assert checked >= 6, f"Expected at least 6 file checksums in tab:checksums, got {checked}"
    print(f"CHECKSUM_TABLE_PARITY_OK ({checked} files verified)")


def check_branding_and_hygiene(tex: str) -> None:
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass in paper/main.tex"
    assert "Lluis Eriksson" in tex, "Canonical author 'Lluis Eriksson' missing"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, (
        "Accented author name detected; must be 'Lluis Eriksson'"
    )
    assert "COMMIT_HASH_PLACEHOLDER" not in tex, "Unfilled COMMIT_HASH_PLACEHOLDER found"
    assert "SHA_" not in tex, "Unfilled SHA_* placeholder found"

    # Check zero em-dashes, en-dashes, or double hyphens in prose (outside comments and verbatim blocks)
    no_verb = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    for lineno, line in enumerate(no_verb.splitlines(), start=1):
        code = line.split("%", 1)[0]
        if "\u2014" in code or "\u2013" in code:
            raise AssertionError(f"Unicode dash detected on line {lineno}: {line}")
        if "--" in code:
            raise AssertionError(f"Double-hyphen '--' detected on line {lineno}: {line}")
    print("BRANDING_AND_HYGIENE_OK")


def main() -> int:
    with open(TEX_PATH, "r", encoding="utf-8") as fh:
        tex = fh.read()
    with open(HP_JSON, "r", encoding="utf-8") as fh:
        hp = json.load(fh)
    check_branding_and_hygiene(tex)
    check_benchmarks_table(tex, hp)
    check_checksums_table(tex)
    print("TEX_PARITY_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
