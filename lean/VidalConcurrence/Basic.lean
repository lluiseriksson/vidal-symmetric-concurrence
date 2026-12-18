/-
  VidalConcurrence/Basic.lean
  Pure-Init Lean 4.36.0 constructive algebraic kernel formalization for:
    Exact O(D, C) Spectral Duality for Theta-Concurrence and Complete Resolution
    of Vidal's Symmetric-State Concurrence Conjecture.
  Author: Lluis Eriksson
  License: MIT
  Axioms strictly subset of {propext, Quot.sound} (zero Classical.choice,
  zero sorry, zero admit, zero native_decide).
-/

namespace VidalConcurrence

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-- Constructive multivariate polynomial normalizer over Int (zero Classical.choice). -/
abbrev Monomial := List Nat
abbrev Poly := List (Int × Monomial)

def evalMon (env : Nat → Int) : Monomial → Int
  | [] => 1
  | v :: vs => env v * evalMon env vs

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMon env m + evalPoly env rest

def insertVar (v : Nat) : Monomial → Monomial
  | [] => [v]
  | w :: ws => if v ≤ w then v :: w :: ws else w :: insertVar v ws

def mulMon : Monomial → Monomial → Monomial
  | [], m => m
  | v :: vs, m => insertVar v (mulMon vs m)

def monLt : Monomial → Monomial → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then monLt as bs else false

def monEq : Monomial → Monomial → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then monEq as bs else false
  | _, _ => false

def insertTerm (c : Int) (m : Monomial) : Poly → Poly
  | [] => if c = 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    if monEq m m' then
      let s := c + c'
      if s = 0 then rest else (s, m') :: rest
    else if monLt m m' then
      if c = 0 then (c', m') :: rest else (c, m) :: (c', m') :: rest
    else
      (c', m') :: insertTerm c m rest

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: rest, q => insertTerm c m (addPoly rest q)

def negPoly : Poly → Poly
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

def scalePoly (k : Int) (m : Monomial) : Poly → Poly
  | [] => []
  | (c, m') :: rest => insertTerm (k * c) (mulMon m m') (scalePoly k m rest)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => addPoly (scalePoly c m q) (mulPoly rest q)

inductive PExpr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)

def PExpr.eval (env : Nat → Int) : PExpr → Int
  | .const c => c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

def PExpr.norm : PExpr → Poly
  | .const c => if c = 0 then [] else [(c, [])]
  | .var i => [(1, [i])]
  | .add a b => addPoly a.norm b.norm
  | .sub a b => addPoly a.norm (negPoly b.norm)
  | .neg a => negPoly a.norm
  | .mul a b => mulPoly a.norm b.norm

private theorem evalMon_insert (env : Nat → Int) (v : Nat) (m : Monomial) :
    evalMon env (insertVar v m) = env v * evalMon env m := by
  induction m with
  | nil => simp [insertVar, evalMon]
  | cons w ws ih =>
    simp only [insertVar]
    split
    · rfl
    · simp only [evalMon, ih]
      rw [← Int.mul_assoc, Int.mul_comm (env w) (env v), Int.mul_assoc]

private theorem evalMon_mul (env : Nat → Int) (m1 m2 : Monomial) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil => simp [mulMon, evalMon]
  | cons v vs ih =>
    simp only [mulMon, evalMon_insert, evalMon, ih, Int.mul_assoc]

private theorem monEq_eq {m1 m2 : Monomial} (h : monEq m1 m2 = true) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [monEq] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monEq] at h
    | cons b bs =>
      simp only [monEq] at h
      split at h
      · next hab => rw [hab, ih h]
      · cases h

private theorem evalPoly_insertTerm (env : Nat → Int) (c : Int) (m : Monomial) (p : Poly) :
    evalPoly env (insertTerm c m p) = c * evalMon env m + evalPoly env p := by
  induction p with
  | nil =>
    simp only [insertTerm]
    split
    · next hc => simp [hc, evalPoly]
    · simp [evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c', m'⟩
    simp only [insertTerm]
    split
    · next hmeq =>
      have hm : m = m' := monEq_eq hmeq
      subst hm
      split
      · next hs =>
        simp only [evalPoly]
        have hdist : c * evalMon env m + c' * evalMon env m = (c + c') * evalMon env m :=
          (Int.add_mul c c' _).symm
        rw [hs, Int.zero_mul] at hdist
        omega
      · simp only [evalPoly]
        rw [Int.add_mul, Int.add_assoc]
    · split
      · split
        · next hc => simp [hc, evalPoly]
        · simp [evalPoly]
      · simp only [evalPoly, ih]
        omega

private theorem evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    simp only [addPoly, evalPoly_insertTerm, evalPoly, ih]
    omega

private theorem evalPoly_negPoly (env : Nat → Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    simp only [negPoly, evalPoly, ih, Int.neg_mul]
    omega

private theorem evalPoly_scalePoly (env : Nat → Int) (k : Int) (m : Monomial) (p : Poly) :
    evalPoly env (scalePoly k m p) = k * evalMon env m * evalPoly env p := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, m'⟩
    simp only [scalePoly, evalPoly_insertTerm, evalMon_mul, evalPoly, ih]
    rw [Int.mul_add]
    have h1 : k * c * (evalMon env m * evalMon env m') = k * evalMon env m * (c * evalMon env m') := by
      rw [Int.mul_assoc k c, ← Int.mul_assoc c (evalMon env m), Int.mul_comm c (evalMon env m),
          Int.mul_assoc (evalMon env m) c, ← Int.mul_assoc k]
    omega

private theorem evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨c, m⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scalePoly, evalPoly, ih, Int.add_mul]

private theorem eval_norm (env : Nat → Int) (e : PExpr) :
    evalPoly env e.norm = e.eval env := by
  induction e with
  | const c =>
    simp only [PExpr.norm, PExpr.eval]
    split
    · next hc => simp [hc, evalPoly]
    · simp [evalPoly, evalMon]
  | var i => simp [PExpr.norm, PExpr.eval, evalPoly, evalMon]
  | add a b iha ihb => simp [PExpr.norm, PExpr.eval, evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp only [PExpr.norm, PExpr.eval, evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
    omega
  | neg a iha => simp [PExpr.norm, PExpr.eval, evalPoly_negPoly, iha]
  | mul a b iha ihb => simp [PExpr.norm, PExpr.eval, evalPoly_mulPoly, iha, ihb]

theorem poly_eq_by_norm (env : Nat → Int) (lhs rhs : PExpr)
    (h : (PExpr.sub lhs rhs).norm = []) : lhs.eval env = rhs.eval env := by
  have hev : evalPoly env (PExpr.sub lhs rhs).norm = 0 := by rw [h]; rfl
  rw [eval_norm] at hev
  simp only [PExpr.eval] at hev
  omega

theorem poly_eq_mod1 (env : Nat → Int) (lhs rhs g1 c1 : PExpr)
    (hg1 : g1.eval env = 0)
    (h : (PExpr.sub (PExpr.sub lhs rhs) (PExpr.mul c1 g1)).norm = []) :
    lhs.eval env = rhs.eval env := by
  have hev : evalPoly env (PExpr.sub (PExpr.sub lhs rhs) (PExpr.mul c1 g1)).norm = 0 := by
    rw [h]; rfl
  rw [eval_norm] at hev
  simp only [PExpr.eval, hg1, Int.mul_zero] at hev
  omega

theorem poly_eq_mod2 (env : Nat → Int) (lhs rhs g1 g2 c1 c2 : PExpr)
    (hg1 : g1.eval env = 0) (hg2 : g2.eval env = 0)
    (h : (PExpr.sub (PExpr.sub (PExpr.sub lhs rhs) (PExpr.mul c1 g1)) (PExpr.mul c2 g2)).norm = []) :
    lhs.eval env = rhs.eval env := by
  have hev : evalPoly env (PExpr.sub (PExpr.sub (PExpr.sub lhs rhs) (PExpr.mul c1 g1)) (PExpr.mul c2 g2)).norm = 0 := by
    rw [h]; rfl
  rw [eval_norm] at hev
  simp only [PExpr.eval, hg1, hg2, Int.mul_zero] at hev
  omega

abbrev V (i : Nat) : PExpr := .var i
abbrev K (c : Int) : PExpr := .const c
abbrev PAdd (a b : PExpr) : PExpr := .add a b
abbrev PSub (a b : PExpr) : PExpr := .sub a b
abbrev PNeg (a : PExpr) : PExpr := .neg a
abbrev PMul (a b : PExpr) : PExpr := .mul a b

local infixl:65 " ⊞ " => PAdd
local infixl:65 " ⊟ " => PSub
local infixl:70 " ⊠ " => PMul

private theorem sq_prod4 (a b c d : Int) :
    (2 * a * b * c * d) * (2 * a * b * c * d) = 4 * (a * a) * (b * b) * (c * c) * (d * d) := by
  let e : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => d
  exact poly_eq_by_norm e
    ((K 2 ⊠ V 0 ⊠ V 1 ⊠ V 2 ⊠ V 3) ⊠ (K 2 ⊠ V 0 ⊠ V 1 ⊠ V 2 ⊠ V 3))
    (K 4 ⊠ (V 0 ⊠ V 0) ⊠ (V 1 ⊠ V 1) ⊠ (V 2 ⊠ V 2) ⊠ (V 3 ⊠ V 3))
    rfl

private theorem sq_prod3 (a b c : Int) :
    (2 * a * b * c) * (2 * a * b * c) = 4 * (a * a) * (b * b) * (c * c) := by
  let e : Nat → Int := fun | 0 => a | 1 => b | _ => c
  exact poly_eq_by_norm e
    ((K 2 ⊠ V 0 ⊠ V 1 ⊠ V 2) ⊠ (K 2 ⊠ V 0 ⊠ V 1 ⊠ V 2))
    (K 4 ⊠ (V 0 ⊠ V 0) ⊠ (V 1 ⊠ V 1) ⊠ (V 2 ⊠ V 2))
    rfl

/-- 1. Universal O(D, C) Cartan D=3 Real-Part Block: (2,2) eigenvalue identity. -/
theorem cartan_d3_entry22 (c s st ct u v : Int)
    (h_hyp : c * c - s * s = u * u)
    (h_circ : st * st + ct * ct = v * v) :
    2 * s * s * st * st - (c * c + s * s) * v * v = -(u * u * v * v + 2 * s * s * ct * ct) := by
  let e : Nat → Int := fun | 0 => c*c | 1 => s*s | 2 => st*st | 3 => ct*ct | 4 => u*u | _ => v*v
  have hl : 2 * s * s * st * st - (c * c + s * s) * v * v =
      2 * (s * s) * (st * st) - (c * c + s * s) * (v * v) := by
    simp only [Int.mul_assoc]
  have hr : -(u * u * v * v + 2 * s * s * ct * ct) =
      -((u * u) * (v * v) + 2 * (s * s) * (ct * ct)) := by
    simp only [Int.mul_assoc]
  rw [hl, hr]
  exact poly_eq_mod2 e
    (K 2 ⊠ V 1 ⊠ V 2 ⊟ (V 0 ⊞ V 1) ⊠ V 5)
    (PNeg (V 4 ⊠ V 5 ⊞ K 2 ⊠ V 1 ⊠ V 3))
    (V 0 ⊟ V 1 ⊟ V 4)
    (V 2 ⊞ V 3 ⊟ V 5)
    (PNeg (V 5))
    (K 2 ⊠ V 1)
    (by change c * c - s * s - u * u = 0; omega)
    (by change st * st + ct * ct - v * v = 0; omega)
    rfl

/-- 2. Universal O(D, C) Cartan D=3 Real-Part Block: Trace of 2x2 block P equals -delta. -/
theorem cartan_d3_blockP_trace (c s st ct u v : Int)
    (h_hyp : c * c - s * s = u * u)
    (h_circ : st * st + ct * ct = v * v) :
    (2 * c * c * st * st - (c * c + s * s) * v * v) + (2 * ct * ct - v * v) * u * u
      = -(2 * s * s * ct * ct) := by
  let e : Nat → Int := fun | 0 => c*c | 1 => s*s | 2 => st*st | 3 => ct*ct | 4 => u*u | _ => v*v
  have hl : (2 * c * c * st * st - (c * c + s * s) * v * v) + (2 * ct * ct - v * v) * u * u =
      (2 * (c * c) * (st * st) - (c * c + s * s) * (v * v)) + (2 * (ct * ct) - v * v) * (u * u) := by
    simp only [Int.mul_assoc]
  have hr : -(2 * s * s * ct * ct) = -(2 * (s * s) * (ct * ct)) := by
    simp only [Int.mul_assoc]
  rw [hl, hr]
  exact poly_eq_mod2 e
    ((K 2 ⊠ V 0 ⊠ V 2 ⊟ (V 0 ⊞ V 1) ⊠ V 5) ⊞ (K 2 ⊠ V 3 ⊟ V 5) ⊠ V 4)
    (PNeg (K 2 ⊠ V 1 ⊠ V 3))
    (V 0 ⊟ V 1 ⊟ V 4)
    (V 2 ⊞ V 3 ⊟ V 5)
    (K 2 ⊠ V 2 ⊟ V 5)
    (K 2 ⊠ V 1 ⊞ K 2 ⊠ V 4)
    (by change c * c - s * s - u * u = 0; omega)
    (by change st * st + ct * ct - v * v = 0; omega)
    rfl

/-- 3. Universal O(D, C) Cartan D=3 Real-Part Block: det(P - u^2 v^2 I_2) = 0. -/
theorem cartan_d3_det_PmI_zero (c s st ct u v : Int)
    (h_hyp : c * c - s * s = u * u)
    (h_circ : st * st + ct * ct = v * v) :
    let p11 := 2 * c * c * st * st - (c * c + s * s) * v * v - u * u * v * v
    let p22 := (2 * ct * ct - v * v) * u * u - u * u * v * v
    let p12 := 2 * c * u * st * ct
    p11 * p22 - p12 * p12 = 0 := by
  dsimp only
  have hp11 : 2 * c * c * st * st - (c * c + s * s) * v * v - u * u * v * v
      = -(2 * (c * c) * (ct * ct)) := by
    have h1 : 2 * c * c * st * st - (c * c + s * s) * v * v - u * u * v * v
        = 2 * (c * c) * (st * st) - (c * c + s * s) * (v * v) - (u * u) * (v * v) := by
      simp only [Int.mul_assoc]
    rw [h1]
    let e : Nat → Int := fun | 0 => c*c | 1 => s*s | 2 => st*st | 3 => ct*ct | 4 => u*u | _ => v*v
    exact poly_eq_mod2 e
      (K 2 ⊠ V 0 ⊠ V 2 ⊟ (V 0 ⊞ V 1) ⊠ V 5 ⊟ V 4 ⊠ V 5)
      (PNeg (K 2 ⊠ V 0 ⊠ V 3))
      (V 0 ⊟ V 1 ⊟ V 4)
      (V 2 ⊞ V 3 ⊟ V 5)
      (V 5)
      (K 2 ⊠ V 0)
      (by change c * c - s * s - u * u = 0; omega)
      (by change st * st + ct * ct - v * v = 0; omega)
      rfl
  have hp22 : (2 * ct * ct - v * v) * u * u - u * u * v * v
      = -(2 * (u * u) * (st * st)) := by
    have h1 : (2 * ct * ct - v * v) * u * u - u * u * v * v
        = (2 * (ct * ct) - (v * v)) * (u * u) - (u * u) * (v * v) := by
      simp only [Int.mul_assoc]
    rw [h1]
    let e : Nat → Int := fun | 0 => st*st | 1 => ct*ct | 2 => u*u | _ => v*v
    exact poly_eq_mod1 e
      ((K 2 ⊠ V 1 ⊟ V 3) ⊠ V 2 ⊟ V 2 ⊠ V 3)
      (PNeg (K 2 ⊠ V 2 ⊠ V 0))
      (V 0 ⊞ V 1 ⊟ V 3)
      (K 2 ⊠ V 2)
      (by change st * st + ct * ct - v * v = 0; omega)
      rfl
  rw [hp11, hp22, sq_prod4 c u st ct]
  let e : Nat → Int := fun | 0 => c*c | 1 => u*u | 2 => st*st | _ => ct*ct
  exact poly_eq_by_norm e
    ((PNeg (K 2 ⊠ V 0 ⊠ V 3)) ⊠ (PNeg (K 2 ⊠ V 1 ⊠ V 2)) ⊟ K 4 ⊠ V 0 ⊠ V 1 ⊠ V 2 ⊠ V 3)
    (K 0)
    rfl

/-- 4. Universal D=3 Cartan Real-Part Block: exact factored characteristic polynomial. -/
theorem cartan_d3_blockP_charpoly (c s st ct u v lam : Int)
    (h_hyp : c * c - s * s = u * u)
    (h_circ : st * st + ct * ct = v * v) :
    let p11 := 2 * c * c * st * st - (c * c + s * s) * v * v
    let p22 := (2 * ct * ct - v * v) * u * u
    let p12 := 2 * c * u * st * ct
    let dlt := 2 * s * s * ct * ct
    (lam - p11) * (lam - p22) - p12 * p12 = (lam - u * u * v * v) * (lam + u * u * v * v + dlt) := by
  dsimp only
  have htr : (2 * c * c * st * st - (c * c + s * s) * v * v) + (2 * ct * ct - v * v) * u * u
      = -(2 * s * s * ct * ct) := cartan_d3_blockP_trace c s st ct u v h_hyp h_circ
  have hdet : (2 * c * c * st * st - (c * c + s * s) * v * v - u * u * v * v)
      * ((2 * ct * ct - v * v) * u * u - u * u * v * v)
      - (2 * c * u * st * ct) * (2 * c * u * st * ct) = 0 :=
    cartan_d3_det_PmI_zero c s st ct u v h_hyp h_circ
  let p11 := 2 * c * c * st * st - (c * c + s * s) * v * v
  let p22 := (2 * ct * ct - v * v) * u * u
  let p12sq := (2 * c * u * st * ct) * (2 * c * u * st * ct)
  let uv := u * u * v * v
  let dlt := 2 * s * s * ct * ct
  let e : Nat → Int := fun | 0 => p11 | 1 => p22 | 2 => p12sq | 3 => uv | 4 => dlt | _ => lam
  exact poly_eq_mod2 e
    ((V 5 ⊟ V 0) ⊠ (V 5 ⊟ V 1) ⊟ V 2)
    ((V 5 ⊟ V 3) ⊠ (V 5 ⊞ V 3 ⊞ V 4))
    (V 0 ⊞ V 1 ⊞ V 4)
    ((V 0 ⊟ V 3) ⊠ (V 1 ⊟ V 3) ⊟ V 2)
    (V 3 ⊟ V 5)
    (K 1)
    (by change p11 + p22 + dlt = 0; omega)
    (by change (p11 - uv) * (p22 - uv) - p12sq = 0; exact hdet)
    rfl

/-- 5. Universal D=2 Cartan Real-Part Block: Spec(Re(K^H J_1 K)) = {+1, -1} identically. -/
theorem cartan_d2_charpoly (c s st ct u v lam : Int)
    (h_hyp : c * c - s * s = u * u)
    (h_circ : st * st + ct * ct = v * v) :
    let r11 := 2 * (c * c * st * st + s * s * ct * ct) - (c * c + s * s) * v * v
    let r22 := 2 * (s * s * st * st + c * c * ct * ct) - (c * c + s * s) * v * v
    let r12 := 2 * (c * c - s * s) * st * ct
    (lam - r11) * (lam - r22) - r12 * r12 = lam * lam - u * u * u * u * v * v * v * v := by
  dsimp only
  -- Simplify r11 = u^2*(st^2 - ct^2), r22 = -u^2*(st^2 - ct^2), r12 = 2*u^2*st*ct!
  have hr11 : 2 * (c * c * st * st + s * s * ct * ct) - (c * c + s * s) * v * v
      = (u * u) * (st * st - ct * ct) := by
    have h1 : 2 * (c * c * st * st + s * s * ct * ct) - (c * c + s * s) * v * v
        = 2 * ((c * c) * (st * st) + (s * s) * (ct * ct)) - (c * c + s * s) * (v * v) := by
      simp only [Int.mul_assoc]
    rw [h1]
    let e : Nat → Int := fun | 0 => c*c | 1 => s*s | 2 => st*st | 3 => ct*ct | 4 => u*u | _ => v*v
    exact poly_eq_mod2 e
      (K 2 ⊠ (V 0 ⊠ V 2 ⊞ V 1 ⊠ V 3) ⊟ (V 0 ⊞ V 1) ⊠ V 5)
      (V 4 ⊠ (V 2 ⊟ V 3))
      (V 0 ⊟ V 1 ⊟ V 4)
      (V 2 ⊞ V 3 ⊟ V 5)
      (V 2 ⊟ V 3)
      (V 0 ⊞ V 1)
      (by change c * c - s * s - u * u = 0; omega)
      (by change st * st + ct * ct - v * v = 0; omega)
      rfl
  have hr22 : 2 * (s * s * st * st + c * c * ct * ct) - (c * c + s * s) * v * v
      = -((u * u) * (st * st - ct * ct)) := by
    have h1 : 2 * (s * s * st * st + c * c * ct * ct) - (c * c + s * s) * v * v
        = 2 * ((s * s) * (st * st) + (c * c) * (ct * ct)) - (c * c + s * s) * (v * v) := by
      simp only [Int.mul_assoc]
    rw [h1]
    let e : Nat → Int := fun | 0 => c*c | 1 => s*s | 2 => st*st | 3 => ct*ct | 4 => u*u | _ => v*v
    exact poly_eq_mod2 e
      (K 2 ⊠ (V 1 ⊠ V 2 ⊞ V 0 ⊠ V 3) ⊟ (V 0 ⊞ V 1) ⊠ V 5)
      (PNeg (V 4 ⊠ (V 2 ⊟ V 3)))
      (V 0 ⊟ V 1 ⊟ V 4)
      (V 2 ⊞ V 3 ⊟ V 5)
      (V 3 ⊟ V 2)
      (V 0 ⊞ V 1)
      (by change c * c - s * s - u * u = 0; omega)
      (by change st * st + ct * ct - v * v = 0; omega)
      rfl
  rw [hr11, hr22, h_hyp, sq_prod3 (u * u) st ct]
  have hr : lam * lam - u * u * u * u * v * v * v * v
      = lam * lam - ((u * u) * (u * u)) * ((v * v) * (v * v)) := by
    simp only [Int.mul_assoc]
  rw [hr]
  let e : Nat → Int := fun | 0 => u*u | 1 => st*st | 2 => ct*ct | 3 => v*v | _ => lam
  exact poly_eq_mod1 e
    ((V 4 ⊟ V 0 ⊠ (V 1 ⊟ V 2)) ⊠ (V 4 ⊟ PNeg (V 0 ⊠ (V 1 ⊟ V 2))) ⊟ K 4 ⊠ (V 0 ⊠ V 0) ⊠ V 1 ⊠ V 2)
    (V 4 ⊠ V 4 ⊟ (V 0 ⊠ V 0) ⊠ (V 3 ⊠ V 3))
    (V 1 ⊞ V 2 ⊟ V 3)
    (PNeg ((V 0 ⊠ V 0) ⊠ (V 1 ⊞ V 2 ⊞ V 3)))
    (by change st * st + ct * ct - v * v = 0; omega)
    rfl

/-- 6. Exact D=3 Sum-of-Squares Deficit Identity for Tr(D Re(K^H J_1 K)). -/
theorem d3_sos_deficit_identity (mu1 mu2 mu3 dlt u1 u2 u3 r2 : Int)
    (h_unit : u1 * u1 + u2 * u2 + u3 * u3 = r2) :
    (2 + dlt) * (mu1 * u1 * u1 + mu2 * u2 * u2 + mu3 * u3 * u3)
      - (1 + dlt) * (mu1 + mu2 + mu3) * r2
    = (mu1 - mu2 - mu3) * r2
      - (2 + dlt) * ((mu1 - mu2) * u2 * u2 + (mu1 - mu3) * u3 * u3)
      - dlt * (mu2 + mu3) * r2 := by
  have hl : (2 + dlt) * (mu1 * u1 * u1 + mu2 * u2 * u2 + mu3 * u3 * u3)
      - (1 + dlt) * (mu1 + mu2 + mu3) * r2
      = (2 + dlt) * (mu1 * (u1 * u1) + mu2 * (u2 * u2) + mu3 * (u3 * u3))
      - (1 + dlt) * (mu1 + mu2 + mu3) * r2 := by simp only [Int.mul_assoc]
  have hr : (mu1 - mu2 - mu3) * r2
      - (2 + dlt) * ((mu1 - mu2) * u2 * u2 + (mu1 - mu3) * u3 * u3)
      - dlt * (mu2 + mu3) * r2
      = (mu1 - mu2 - mu3) * r2
      - (2 + dlt) * ((mu1 - mu2) * (u2 * u2) + (mu1 - mu3) * (u3 * u3))
      - dlt * (mu2 + mu3) * r2 := by simp only [Int.mul_assoc]
  rw [hl, hr]
  let e : Nat → Int := fun | 0 => mu1 | 1 => mu2 | 2 => mu3 | 3 => dlt | 4 => u1*u1 | 5 => u2*u2 | 6 => u3*u3 | _ => r2
  exact poly_eq_mod1 e
    ((K 2 ⊞ V 3) ⊠ (V 0 ⊠ V 4 ⊞ V 1 ⊠ V 5 ⊞ V 2 ⊠ V 6)
      ⊟ (K 1 ⊞ V 3) ⊠ (V 0 ⊞ V 1 ⊞ V 2) ⊠ V 7)
    ((V 0 ⊟ V 1 ⊟ V 2) ⊠ V 7
      ⊟ (K 2 ⊞ V 3) ⊠ ((V 0 ⊟ V 1) ⊠ V 5 ⊞ (V 0 ⊟ V 2) ⊠ V 6)
      ⊟ V 3 ⊠ (V 1 ⊞ V 2) ⊠ V 7)
    (V 4 ⊞ V 5 ⊞ V 6 ⊟ V 7)
    ((V 3 ⊞ K 2) ⊠ V 0)
    (by change u1 * u1 + u2 * u2 + u3 * u3 - r2 = 0; omega)
    rfl

/-- 7. Exact D=3 Nonnegativity of Deficit. -/
theorem d3_deficit_nonneg (mu1 mu2 mu3 dlt u2 u3 r2 : Int)
    (h12 : mu2 ≤ mu1) (h23 : mu3 ≤ mu2) (h30 : 0 ≤ mu3)
    (hd : 0 ≤ dlt) (hr : 0 ≤ r2) :
    0 ≤ (2 + dlt) * ((mu1 - mu2) * (u2 * u2) + (mu1 - mu3) * (u3 * u3)) + dlt * (mu2 + mu3) * r2 := by
  have hu2 : 0 ≤ u2 * u2 := sq_nonneg u2
  have hu3 : 0 ≤ u3 * u3 := sq_nonneg u3
  have h1 : 0 ≤ (mu1 - mu2) * (u2 * u2) := Int.mul_nonneg (by omega) hu2
  have h2 : 0 ≤ (mu1 - mu3) * (u3 * u3) := Int.mul_nonneg (by omega) hu3
  have h3 : 0 ≤ (2 + dlt) * ((mu1 - mu2) * (u2 * u2) + (mu1 - mu3) * (u3 * u3)) :=
    Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ dlt * (mu2 + mu3) * r2 :=
    Int.mul_nonneg (Int.mul_nonneg hd (by omega)) hr
  omega

/-- 8. Universal D=4 Upper-Bound Inequality for Theorem 2. -/
theorem uhlmann_d4_upper_bound (mu1 mu2 mu3 mu4 s1 s2 s3 s4 r2 : Int)
    (h12 : mu2 ≤ mu1) (h23 : mu3 ≤ mu2) (h34 : mu4 ≤ mu3)
    (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4)
    (hsum : s1 + s2 + s3 + s4 = r2) :
    2 * (mu1 * s1 + mu2 * s2 + mu3 * s3 + mu4 * s4) - (mu1 + mu2 + mu3 + mu4) * r2
      ≤ (mu1 - mu2 - mu3 - mu4) * r2 := by
  let e : Nat → Int := fun | 0 => mu1 | 1 => mu2 | 2 => mu3 | 3 => mu4 | 4 => s1 | 5 => s2 | 6 => s3 | 7 => s4 | _ => r2
  have h_id :
      (mu1 - mu2 - mu3 - mu4) * r2
        - (2 * (mu1 * s1 + mu2 * s2 + mu3 * s3 + mu4 * s4) - (mu1 + mu2 + mu3 + mu4) * r2)
      = 2 * ((mu1 - mu2) * s2 + (mu1 - mu3) * s3 + (mu1 - mu4) * s4) :=
    poly_eq_mod1 e
      ((V 0 ⊟ V 1 ⊟ V 2 ⊟ V 3) ⊠ V 8
        ⊟ (K 2 ⊠ (V 0 ⊠ V 4 ⊞ V 1 ⊠ V 5 ⊞ V 2 ⊠ V 6 ⊞ V 3 ⊠ V 7) ⊟ (V 0 ⊞ V 1 ⊞ V 2 ⊞ V 3) ⊠ V 8))
      (K 2 ⊠ ((V 0 ⊟ V 1) ⊠ V 5 ⊞ (V 0 ⊟ V 2) ⊠ V 6 ⊞ (V 0 ⊟ V 3) ⊠ V 7))
      (V 4 ⊞ V 5 ⊞ V 6 ⊞ V 7 ⊟ V 8)
      (PNeg (K 2 ⊠ V 0))
      (by change s1 + s2 + s3 + s4 - r2 = 0; omega)
      rfl
  have t2 : 0 ≤ (mu1 - mu2) * s2 := Int.mul_nonneg (by omega) hs2
  have t3 : 0 ≤ (mu1 - mu3) * s3 := Int.mul_nonneg (by omega) hs3
  have t4 : 0 ≤ (mu1 - mu4) * s4 := Int.mul_nonneg (by omega) hs4
  omega

/-- 9. Exact AM-GM Witness Inequality (denominator-cleared). -/
theorem amgm_witness_cleared (t vp vm : Int) :
    4 * (t * t) * vp * vm ≤ (t * t * vp + vm) * (t * t * vp + vm) := by
  let e : Nat → Int := fun | 0 => t*t | 1 => vp | _ => vm
  have h : (t * t * vp + vm) * (t * t * vp + vm) - 4 * (t * t) * vp * vm
      = (t * t * vp - vm) * (t * t * vp - vm) :=
    poly_eq_by_norm e
      ((V 0 ⊠ V 1 ⊞ V 2) ⊠ (V 0 ⊠ V 1 ⊞ V 2) ⊟ K 4 ⊠ V 0 ⊠ V 1 ⊠ V 2)
      ((V 0 ⊠ V 1 ⊟ V 2) ⊠ (V 0 ⊠ V 1 ⊟ V 2))
      rfl
  have hsq : 0 ≤ (t * t * vp - vm) * (t * t * vp - vm) := sq_nonneg _
  omega

/-- 10. Exact Vidal N-Cancellation Identities (all N >= 2). -/
theorem vidal_N_cancellation_minus (N s2 : Int) :
    4 * N * N - 4 * (N + N * (N - 1) * s2) = 4 * N * (N - 1) * (1 - s2) := by
  let e : Nat → Int := fun | 0 => N | _ => s2
  exact poly_eq_by_norm e
    (K 4 ⊠ V 0 ⊠ V 0 ⊟ K 4 ⊠ (V 0 ⊞ V 0 ⊠ (V 0 ⊟ K 1) ⊠ V 1))
    (K 4 ⊠ V 0 ⊠ (V 0 ⊟ K 1) ⊠ (K 1 ⊟ V 1))
    rfl

theorem vidal_N_cancellation_plus (N s2 : Int) :
    4 * N * (N - 2) + 4 * (N + N * (N - 1) * s2) = 4 * N * (N - 1) * (1 + s2) := by
  let e : Nat → Int := fun | 0 => N | _ => s2
  exact poly_eq_by_norm e
    (K 4 ⊠ V 0 ⊠ (V 0 ⊟ K 2) ⊞ K 4 ⊠ (V 0 ⊞ V 0 ⊠ (V 0 ⊟ K 1) ⊠ V 1))
    (K 4 ⊠ V 0 ⊠ (V 0 ⊟ K 1) ⊠ (K 1 ⊞ V 1))
    rfl

theorem vidal_N_cancellation_linear (N s1 : Int) :
    4 * (N - 1) * (N * s1) = 4 * N * (N - 1) * s1 := by
  let e : Nat → Int := fun | 0 => N | _ => s1
  exact poly_eq_by_norm e
    (K 4 ⊠ (V 0 ⊟ K 1) ⊠ (V 0 ⊠ V 1))
    (K 4 ⊠ V 0 ⊠ (V 0 ⊟ K 1) ⊠ V 1)
    rfl

/-- 11. Exact Class III Pure-State Geodesic Arc Identity (Theorem 4(c)). -/
theorem pure_state_arc_identity (q s nx ny nz : Int)
    (h_unit : nx * nx + ny * ny + nz * nz = q * q) :
    let two_r := (q - s) * nx * nx + (q + s) * ny * ny
    let lhs := (2 * q * q * q - two_r) * (2 * q * q * q - two_r)
               - 4 * q * q * (q * q - s * s) * nz * nz
               - (two_r - 2 * q * q * s) * (two_r - 2 * q * q * s)
    lhs = 8 * q * q * s * (q - s) * nx * nx := by
  dsimp only
  let A := (q - s) * nx * nx + (q + s) * ny * ny
  have hdiff : (2 * q * q * q - A) * (2 * q * q * q - A) - (A - 2 * q * q * s) * (A - 2 * q * q * s)
      = 4 * (q * q) * (q - s) * ((q * q) * (q + s) - A) := by
    have hq3 : 2 * q * q * q = 2 * (q * q) * q := by simp only [Int.mul_assoc]
    have hq2s : 2 * q * q * s = 2 * (q * q) * s := by simp only [Int.mul_assoc]
    rw [hq3, hq2s]
    let e : Nat → Int := fun | 0 => q | 1 => s | 2 => q*q | _ => A
    exact poly_eq_by_norm e
      ((K 2 ⊠ V 2 ⊠ V 0 ⊟ V 3) ⊠ (K 2 ⊠ V 2 ⊠ V 0 ⊟ V 3)
        ⊟ (V 3 ⊟ K 2 ⊠ V 2 ⊠ V 1) ⊠ (V 3 ⊟ K 2 ⊠ V 2 ⊠ V 1))
      (K 4 ⊠ V 2 ⊠ (V 0 ⊟ V 1) ⊠ (V 2 ⊠ (V 0 ⊞ V 1) ⊟ V 3))
      rfl
  have hlin : (q * q) * (q + s) - A = (q + s) * (nz * nz) + 2 * s * (nx * nx) := by
    have hA : A = (q - s) * (nx * nx) + (q + s) * (ny * ny) := by simp only [A, Int.mul_assoc]
    rw [hA]
    let e : Nat → Int := fun | 0 => q | 1 => s | 2 => q*q | 3 => nx*nx | 4 => ny*ny | _ => nz*nz
    exact poly_eq_mod1 e
      (V 2 ⊠ (V 0 ⊞ V 1) ⊟ ((V 0 ⊟ V 1) ⊠ V 3 ⊞ (V 0 ⊞ V 1) ⊠ V 4))
      ((V 0 ⊞ V 1) ⊠ V 5 ⊞ K 2 ⊠ V 1 ⊠ V 3)
      (V 3 ⊞ V 4 ⊞ V 5 ⊟ V 2)
      (PNeg (V 0 ⊞ V 1))
      (by change nx * nx + ny * ny + nz * nz - q * q = 0; omega)
      rfl
  have hsub : (2 * q * q * q - A) * (2 * q * q * q - A)
      - 4 * q * q * (q * q - s * s) * nz * nz
      - (A - 2 * q * q * s) * (A - 2 * q * q * s)
      = ((2 * q * q * q - A) * (2 * q * q * q - A) - (A - 2 * q * q * s) * (A - 2 * q * q * s))
      - 4 * (q * q) * (q * q - s * s) * (nz * nz) := by
    have h1 : 4 * q * q * (q * q - s * s) * nz * nz = 4 * (q * q) * (q * q - s * s) * (nz * nz) := by
      simp only [Int.mul_assoc]
    rw [h1]; omega
  rw [hsub, hdiff, hlin]
  have hr : 8 * q * q * s * (q - s) * nx * nx = 8 * (q * q) * s * (q - s) * (nx * nx) := by
    simp only [Int.mul_assoc]
  rw [hr]
  let e : Nat → Int := fun | 0 => q | 1 => s | 2 => q*q | 3 => nx*nx | _ => nz*nz
  exact poly_eq_by_norm e
    (K 4 ⊠ V 2 ⊠ (V 0 ⊟ V 1) ⊠ ((V 0 ⊞ V 1) ⊠ V 4 ⊞ K 2 ⊠ V 1 ⊠ V 3)
      ⊟ K 4 ⊠ V 2 ⊠ (V 0 ⊠ V 0 ⊟ V 1 ⊠ V 1) ⊠ V 4)
    (K 8 ⊠ V 2 ⊠ V 1 ⊠ (V 0 ⊟ V 1) ⊠ V 3)
    rfl

/-- 12. Exact Class II Rank-2 Jordan Boundary Uniqueness Identity (Theorem 4(d)). -/
theorem jordan_boundary_uniqueness_identity (q p st ct : Int)
    (h_circ : st * st + ct * ct = q * q) :
    let two_r := (q - p) * st * st + 2 * p * ct * ct
    let two_a := (q - p) * ct
    let lhs := (2 * q * q * q - two_r) * (2 * q * q * q - two_r)
               - 4 * q * q * two_a * two_a
               - (two_r - 2 * q * q * p) * (two_r - 2 * q * q * p)
    lhs = 8 * q * q * p * (q - p) * st * st := by
  dsimp only
  let A := (q - p) * st * st + 2 * p * ct * ct
  have ha : 4 * q * q * ((q - p) * ct) * ((q - p) * ct)
      = 4 * (q * q) * ((q - p) * (q - p)) * (ct * ct) := by
    have h0 : 4 * q * q * ((q - p) * ct) * ((q - p) * ct)
        = 4 * (q * q) * ((q - p) * ct) * ((q - p) * ct) := by simp only [Int.mul_assoc]
    rw [h0]
    let e0 : Nat → Int := fun | 0 => q*q | 1 => q - p | _ => ct
    exact poly_eq_by_norm e0
      (K 4 ⊠ V 0 ⊠ (V 1 ⊠ V 2) ⊠ (V 1 ⊠ V 2))
      (K 4 ⊠ V 0 ⊠ (V 1 ⊠ V 1) ⊠ (V 2 ⊠ V 2))
      rfl
  have hdiff : (2 * q * q * q - A) * (2 * q * q * q - A) - (A - 2 * q * q * p) * (A - 2 * q * q * p)
      = 4 * (q * q) * (q - p) * ((q * q) * (q + p) - A) := by
    have hq3 : 2 * q * q * q = 2 * (q * q) * q := by simp only [Int.mul_assoc]
    have hq2p : 2 * q * q * p = 2 * (q * q) * p := by simp only [Int.mul_assoc]
    rw [hq3, hq2p]
    let e : Nat → Int := fun | 0 => q | 1 => p | 2 => q*q | _ => A
    exact poly_eq_by_norm e
      ((K 2 ⊠ V 2 ⊠ V 0 ⊟ V 3) ⊠ (K 2 ⊠ V 2 ⊠ V 0 ⊟ V 3)
        ⊟ (V 3 ⊟ K 2 ⊠ V 2 ⊠ V 1) ⊠ (V 3 ⊟ K 2 ⊠ V 2 ⊠ V 1))
      (K 4 ⊠ V 2 ⊠ (V 0 ⊟ V 1) ⊠ (V 2 ⊠ (V 0 ⊞ V 1) ⊟ V 3))
      rfl
  have hlin : (q * q) * (q + p) - A = (q - p) * (ct * ct) + 2 * p * (st * st) := by
    have hA : A = (q - p) * (st * st) + 2 * p * (ct * ct) := by simp only [A, Int.mul_assoc]
    rw [hA]
    let e : Nat → Int := fun | 0 => q | 1 => p | 2 => q*q | 3 => st*st | _ => ct*ct
    exact poly_eq_mod1 e
      (V 2 ⊠ (V 0 ⊞ V 1) ⊟ ((V 0 ⊟ V 1) ⊠ V 3 ⊞ K 2 ⊠ V 1 ⊠ V 4))
      ((V 0 ⊟ V 1) ⊠ V 4 ⊞ K 2 ⊠ V 1 ⊠ V 3)
      (V 3 ⊞ V 4 ⊟ V 2)
      (PNeg (V 0 ⊞ V 1))
      (by change st * st + ct * ct - q * q = 0; omega)
      rfl
  have hsub : (2 * q * q * q - A) * (2 * q * q * q - A)
      - 4 * q * q * ((q - p) * ct) * ((q - p) * ct)
      - (A - 2 * q * q * p) * (A - 2 * q * q * p)
      = ((2 * q * q * q - A) * (2 * q * q * q - A) - (A - 2 * q * q * p) * (A - 2 * q * q * p))
      - 4 * (q * q) * ((q - p) * (q - p)) * (ct * ct) := by
    rw [ha]; omega
  rw [hsub, hdiff, hlin]
  have hr : 8 * q * q * p * (q - p) * st * st = 8 * (q * q) * p * (q - p) * (st * st) := by
    simp only [Int.mul_assoc]
  rw [hr]
  let e : Nat → Int := fun | 0 => q | 1 => p | 2 => q*q | 3 => st*st | _ => ct*ct
  exact poly_eq_by_norm e
    (K 4 ⊠ V 2 ⊠ (V 0 ⊟ V 1) ⊠ ((V 0 ⊟ V 1) ⊠ V 4 ⊞ K 2 ⊠ V 1 ⊠ V 3)
      ⊟ K 4 ⊠ V 2 ⊠ ((V 0 ⊟ V 1) ⊠ (V 0 ⊟ V 1)) ⊠ V 4)
    (K 8 ⊠ V 2 ⊠ V 1 ⊠ (V 0 ⊟ V 1) ⊠ V 3)
    rfl

/-- 13. Exact Theorem 5 All-N Singlet-Dominated Family Identities (all N >= 2). -/
theorem pi_singlet_family_normalization (N : Int) :
    N + (N - 2) + (N - 2) * (N - 1) = N * (N - 1) := by
  let e : Nat → Int := fun _ => N
  exact poly_eq_by_norm e
    (V 0 ⊞ (V 0 ⊟ K 2) ⊞ (V 0 ⊟ K 2) ⊠ (V 0 ⊟ K 1))
    (V 0 ⊠ (V 0 ⊟ K 1))
    rfl

theorem pi_singlet_family_concurrence_gap (N : Int) :
    N - (N - 2) = 2 ∧ (N - 2) + N = 2 * (N - 1) ∧ (N - 2) - N = -2 := by
  refine ⟨by omega, by omega, by omega⟩

/-- 14. Exact Theorem 5 Separable Werner False-Positive Identity. -/
theorem pi_werner_false_positive (ps q : Int) :
    (q - ps) - (q - ps) - (q - ps) + 3 * ps = 4 * ps - q := by
  omega

/-- 15. Exact Perturbation Trace Bound: for every D >= 2, 2 - D <= 0. -/
theorem perturbation_trace_nonpos (D : Int) (hD : 2 ≤ D) : 2 - D ≤ 0 := by
  omega

/-- 16. Exact Rational D=3 O(3, C) Trace Certificate for B(3, 1) (c = 5/4, s = 3/4). -/
theorem rational_d3_trace_certificate :
    let c : Int := 5
    let s : Int := 3
    let u : Int := 4
    let tr_num : Int := -(u * u + 4 * s * s)
    c * c - s * s = u * u ∧ tr_num = -52 ∧ tr_num ≤ -(u * u) := by
  refine ⟨rfl, rfl, by decide⟩

/-- 17. Exact Rational Class V Constancy Certificate for B(3, 1) at n = (2/3, 2/3, 1/3). -/
theorem rational_classV_constancy_witness :
    let tr_num : Int := 21
    let tr_den : Int := 4
    let mu_num : Int := 4
    let mu_den : Int := 21
    let r_num : Int := 8
    let r_den : Int := 21
    let two_an_num : Int := 5
    let two_an_den : Int := 21
    (tr_den * mu_den = tr_num * mu_num)
    ∧ (r_den - r_num) * (r_den - r_num) - two_an_num * two_an_num
      = (r_num + mu_num) * (r_num + mu_num)
    ∧ r_den = two_an_den := by
  refine ⟨rfl, rfl, rfl⟩

/-- 18. Exact Unclipped-vs-Clipped Equivalence. -/
theorem max_zero_unclipped (x : Int) : (0 ≤ x → max 0 x = x) ∧ (x ≤ 0 → max 0 x = 0) := by
  refine ⟨by intro h; omega, by intro h; omega⟩

end VidalConcurrence
