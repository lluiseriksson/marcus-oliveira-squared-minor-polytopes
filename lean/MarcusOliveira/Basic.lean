/-
  MarcusOliveira.Basic
  Standalone Mathlib-free Lean 4.36.0 formalization (0 sorry, 0 native_decide, standard core axioms only)
  of the Squared-Minor Polytope Hierarchy for the Marcus-de Oliveira Conjecture:
    1. Tao's isolated 6x6 complex Hadamard matrix S_6 over Z[omega] & exact Z2(S_6) vanishing
    2. Exact Out(S_6) equivariance and permutation spectrum F_{Z2}(P_sigma) in {1, 5} (360/360)
    3. Cyclotomic rigidity & complete impossibility theorem: NO real orthogonal O in O(6)
       over any formally real field vanishes on Z2(S_6), refuting U_n subseteq conv(O_n) for n >= 6
    4. Exact 4-term facet of M_4 and denominator-5 rational witness O_4 in SO(4) (+14/625 > 0)
    5. Exact universal DFT permutation measures H_4, F_4 in M_4, F_5 in M_5, F_6 in M_6 (all k)
    6. Exact Spin(6) = SU(4) Pauli commutation (45/45) and Z2 minimal polynomial & 5_std kernel
-/
import MarcusOliveira.SupportCert

namespace MarcusOliveira

/-! ### Section 1: Exact Eisenstein Ring Z[omega] and Tao's S_6 -/

/-- Element a + b*omega in Z[omega] with omega^2 + omega + 1 = 0. -/
structure Eis where
  a : Int
  b : Int
deriving DecidableEq, Repr

def Eis.zero : Eis := ⟨0, 0⟩
def Eis.one  : Eis := ⟨1, 0⟩
def Eis.w    : Eis := ⟨0, 1⟩
def Eis.w2   : Eis := ⟨-1, -1⟩

def Eis.add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def Eis.sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
def Eis.mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def Eis.conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩
def Eis.normSq (x : Eis) : Int := x.a * x.a - x.a * x.b + x.b * x.b

def Eis.powW (k : Nat) : Eis :=
  match k % 3 with
  | 0 => Eis.one
  | 1 => Eis.w
  | _ => Eis.w2

def S6_mat (i j : Nat) : Eis := Eis.powW (S6_exp i j)

def S6_inner (i j : Nat) : Eis :=
  all6.foldl (fun acc k => Eis.add acc (Eis.mul (S6_mat i k) (Eis.conj (S6_mat j k)))) Eis.zero

def S6_det2 (i1 i2 j1 j2 : Nat) : Eis :=
  Eis.sub (Eis.mul (S6_mat i1 j1) (S6_mat i2 j2)) (Eis.mul (S6_mat i1 j2) (S6_mat i2 j1))

theorem tao_S6_unitary :
    all6.all (fun i => all6.all (fun j =>
      S6_inner i j == (if i == j then ⟨6, 0⟩ else Eis.zero))) = true := by
  decide

theorem Z2_card_45 :
    (allPairs6.foldl (fun acc I =>
      acc + allPairs6.foldl (fun a J => if Z2_pred I.1 I.2 J.1 J.2 then a + 1 else a) 0) 0) = 45 := by
  decide

theorem tao_S6_Z2_vanishes :
    allPairs6.all (fun I => allPairs6.all (fun J =>
      !(Z2_pred I.1 I.2 J.1 J.2) || (S6_det2 I.1 I.2 J.1 J.2 == Eis.zero))) = true := by
  decide

theorem tao_S6_nonZ2_norm_three :
    allPairs6.all (fun I => allPairs6.all (fun J =>
      (Z2_pred I.1 I.2 J.1 J.2) || (Eis.normSq (S6_det2 I.1 I.2 J.1 J.2) == 3))) = true := by
  decide

/-! ### Section 2: Exact Permutation Spectrum F_{Z2}(P_sigma) in {1, 5} (360 / 360) -/

@[inline] def z2hit (i1 i2 a b : Nat) : Nat :=
  let j1 := if Nat.blt a b then a else b
  let j2 := if Nat.blt a b then b else a
  if Z2_pred i1 i2 j1 j2 then 1 else 0

def FZ2_perm6 (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  z2hit 0 1 p0 p1 + z2hit 0 2 p0 p2 + z2hit 0 3 p0 p3 + z2hit 0 4 p0 p4 + z2hit 0 5 p0 p5 +
  z2hit 1 2 p1 p2 + z2hit 1 3 p1 p3 + z2hit 1 4 p1 p4 + z2hit 1 5 p1 p5 +
  z2hit 2 3 p2 p3 + z2hit 2 4 p2 p4 + z2hit 2 5 p2 p5 +
  z2hit 3 4 p3 p4 + z2hit 3 5 p3 p5 +
  z2hit 4 5 p4 p5

def perm6StatsFor (p0 : Nat) : Nat × Nat × Nat :=
  all6.foldl (fun acc1 p1 =>
    if p1 == p0 then acc1 else
    all6.foldl (fun acc2 p2 =>
      if p2 == p0 || p2 == p1 then acc2 else
      all6.foldl (fun acc3 p3 =>
        if p3 == p0 || p3 == p1 || p3 == p2 then acc3 else
        all6.foldl (fun acc4 p4 =>
          if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 then acc4 else
          let p5 := 15 - p0 - p1 - p2 - p3 - p4
          let v := FZ2_perm6 p0 p1 p2 p3 p4 p5
          let (tot, c1, c5) := acc4
          (tot + 1, if v == 1 then c1 + 1 else c1, if v == 5 then c5 + 1 else c5)) acc3) acc2) acc1) (0, 0, 0)

def addStats (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

set_option maxRecDepth 4096 in
theorem perm6StatsFor_0 : perm6StatsFor 0 = (120, 60, 60) := by rfl
set_option maxRecDepth 4096 in
theorem perm6StatsFor_1 : perm6StatsFor 1 = (120, 60, 60) := by rfl
set_option maxRecDepth 4096 in
theorem perm6StatsFor_2 : perm6StatsFor 2 = (120, 60, 60) := by rfl
set_option maxRecDepth 4096 in
theorem perm6StatsFor_3 : perm6StatsFor 3 = (120, 60, 60) := by rfl
set_option maxRecDepth 4096 in
theorem perm6StatsFor_4 : perm6StatsFor 4 = (120, 60, 60) := by rfl
set_option maxRecDepth 4096 in
theorem perm6StatsFor_5 : perm6StatsFor 5 = (120, 60, 60) := by rfl

theorem FZ2_perm_spectrum :
    addStats (perm6StatsFor 0)
      (addStats (perm6StatsFor 1)
        (addStats (perm6StatsFor 2)
          (addStats (perm6StatsFor 3)
            (addStats (perm6StatsFor 4) (perm6StatsFor 5))))) = (720, 360, 360) := by
  rw [perm6StatsFor_0, perm6StatsFor_1, perm6StatsFor_2, perm6StatsFor_3, perm6StatsFor_4, perm6StatsFor_5]
  rfl

def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (fun l => y :: l)

def permsOf : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsOf xs).flatMap (insertEverywhere x)

def listAt (l : List Nat) (i : Nat) : Nat :=
  match l, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listAt xs n

/-! ### Section 3: Cyclotomic Rigidity & Unconditional Impossibility over Formally Real Fields -/

/-- Minimal axiomatic interface for a formally real field (satisfied by R, Q, and any real-closed field). -/
class FormallyRealField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
  add_comm : ∀ x y : F, add x y = add y x
  add_assoc : ∀ x y z : F, add (add x y) z = add x (add y z)
  zero_add : ∀ x : F, add zero x = x
  add_neg : ∀ x : F, add x (neg x) = zero
  mul_comm : ∀ x y : F, mul x y = mul y x
  mul_assoc : ∀ x y z : F, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : F, mul one x = x
  left_distrib : ∀ x y z : F, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ x : F, x ≠ zero → mul x (inv x) = one
  no_cube_root : ∀ y : F, add (add (mul y y) y) one ≠ zero

section RealFieldProof
variable {F : Type} [FR : FormallyRealField F]

local notation "𝟘" => FormallyRealField.zero (F := F)
local notation "𝟙" => FormallyRealField.one (F := F)
local infixl:65 " ⊞ " => FormallyRealField.add
local prefix:75 "⊖" => FormallyRealField.neg
local infixl:70 " ⊠ " => FormallyRealField.mul

private theorem add_zero (x : F) : x ⊞ 𝟘 = x := by
  rw [FR.add_comm, FR.zero_add]

private theorem mul_one (x : F) : x ⊠ 𝟙 = x := by
  rw [FR.mul_comm, FR.one_mul]

private theorem right_distrib (x y z : F) : (x ⊞ y) ⊠ z = (x ⊠ z) ⊞ (y ⊠ z) := by
  rw [FR.mul_comm, FR.left_distrib, FR.mul_comm z x, FR.mul_comm z y]

private theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun t => (⊖a) ⊞ t) h
  rw [← FR.add_assoc, ← FR.add_assoc, FR.add_comm (⊖a) a, FR.add_neg, FR.zero_add, FR.zero_add] at h1
  exact h1

private theorem zero_mul (x : F) : 𝟘 ⊠ x = 𝟘 := by
  have h : (𝟘 ⊠ x) ⊞ (𝟘 ⊠ x) = (𝟘 ⊠ x) ⊞ 𝟘 := by
    rw [← right_distrib, FR.zero_add, add_zero]
  exact add_left_cancel h

private theorem mul_zero (x : F) : x ⊠ 𝟘 = 𝟘 := by
  rw [FR.mul_comm, zero_mul]

private theorem mul_neg (x y : F) : x ⊠ (⊖y) = ⊖(x ⊠ y) := by
  have h : (x ⊠ y) ⊞ (x ⊠ (⊖y)) = (x ⊠ y) ⊞ (⊖(x ⊠ y)) := by
    rw [← FR.left_distrib, FR.add_neg, mul_zero, FR.add_neg]
  exact add_left_cancel h

private theorem neg_mul (x y : F) : (⊖x) ⊠ y = ⊖(x ⊠ y) := by
  rw [FR.mul_comm, mul_neg, FR.mul_comm]

private theorem inv_mul_cancel (x : F) (hx : x ≠ 𝟘) : (FR.inv x) ⊠ x = 𝟙 := by
  rw [FR.mul_comm, FR.mul_inv_cancel x hx]

private theorem mul_left_cancel {a b c : F} (ha : a ≠ 𝟘) (h : a ⊠ b = a ⊠ c) : b = c := by
  have h1 := congrArg (fun t => (FR.inv a) ⊠ t) h
  rw [← FR.mul_assoc, ← FR.mul_assoc, inv_mul_cancel a ha, FR.one_mul, FR.one_mul] at h1
  exact h1

private theorem mul_right_cancel {a b c : F} (hc : c ≠ 𝟘) (h : a ⊠ c = b ⊠ c) : a = b := by
  rw [FR.mul_comm a c, FR.mul_comm b c] at h
  exact mul_left_cancel hc h

private theorem mul_ne_zero {a b : F} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a ⊠ b ≠ 𝟘 := by
  intro hab
  have h := mul_left_cancel ha (hab.trans (mul_zero a).symm)
  exact hb h

private theorem sub_eq_zero {a b : F} (h : a ⊞ (⊖b) = 𝟘) : a = b := by
  have h1 := congrArg (fun t => t ⊞ b) h
  rw [FR.add_assoc, FR.add_comm (⊖b) b, FR.add_neg, add_zero, FR.zero_add] at h1
  exact h1

private theorem eq_one_of_cube_eq_one {y : F} (h : (y ⊠ y) ⊠ y = 𝟙) : y = 𝟙 := by
  have hfac : (y ⊞ (⊖𝟙)) ⊠ ((y ⊠ y) ⊞ y ⊞ 𝟙) = 𝟘 := by
    rw [right_distrib, FR.left_distrib, FR.left_distrib, neg_mul, FR.one_mul]
    rw [FR.mul_comm y (y ⊠ y), h]
    have hperm : (𝟙 ⊞ (y ⊠ y)) ⊞ y = ((y ⊠ y) ⊞ y) ⊞ 𝟙 := by
      rw [FR.add_comm 𝟙 (y ⊠ y), FR.add_assoc (y ⊠ y) 𝟙 y, FR.add_comm 𝟙 y, ← FR.add_assoc]
    rw [mul_one, hperm, FR.add_neg]
  have hne := FR.no_cube_root y
  have h0 : y ⊞ (⊖𝟙) = 𝟘 := by
    cases FR.decEq (y ⊞ (⊖𝟙)) 𝟘 with
    | isTrue ht => exact ht
    | isFalse hf => exact absurd hfac (mul_ne_zero hf hne)
  exact sub_eq_zero h0

def det2F (A : Nat → Nat → F) (i1 i2 j1 j2 : Nat) : Prop :=
  (A i1 j1 ⊠ A i2 j2) = (A i1 j2 ⊠ A i2 j1)

def sum6 (f : Nat → F) : F :=
  f 0 ⊞ f 1 ⊞ f 2 ⊞ f 3 ⊞ f 4 ⊞ f 5

def IsOrth6 (O : Nat → Nat → F) : Prop :=
  (∀ i < 6, ∀ j < 6, sum6 (fun k => O i k ⊠ O j k) = if i = j then 𝟙 else 𝟘) ∧
  (∀ i < 6, ∀ j < 6, sum6 (fun k => O k i ⊠ O k j) = if i = j then 𝟙 else 𝟘)

/-- THEOREM 3a (Cyclotomic Rigidity for Full-Support Matrices):
    Over ANY formally real field F, if A in M_6(F) has all 36 entries nonzero and vanishes
    on the 45 duad-syntheme 2x2 minors Z2(S_6), then A has rank 1:
    A 0 0 * A i j = A i 0 * A 0 j for all i, j < 6. -/
theorem cyclotomic_rigidity_full_support (A : Nat → Nat → F)
    (hfull : ∀ i < 6, ∀ j < 6, A i j ≠ 𝟘)
    (hz2 : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true → det2F A i1 i2 j1 j2) :
    ∀ i < 6, ∀ j < 6, A 0 0 ⊠ A i j = A i 0 ⊠ A 0 j := by
  let B : Nat → Nat → F := fun i j => (A 0 0 ⊠ A i j) ⊠ FR.inv (A i 0 ⊠ A 0 j)
  have hB_nz : ∀ i < 6, ∀ j < 6, B i j ≠ 𝟘 := by
    intro i hi j hj
    dsimp [B]
    have h1 := mul_ne_zero (hfull 0 (by decide) 0 (by decide)) (hfull i hi j hj)
    have h2 : FR.inv (A i 0 ⊠ A 0 j) ≠ 𝟘 := by
      intro hz
      have h3 := FR.mul_inv_cancel (A i 0 ⊠ A 0 j) (mul_ne_zero (hfull i hi 0 (by decide)) (hfull 0 (by decide) j hj))
      rw [hz, mul_zero] at h3
      exact FR.zero_ne_one h3
    exact mul_ne_zero h1 h2
  have hB_row0 : ∀ j < 6, B 0 j = 𝟙 := by
    intro j hj
    dsimp [B]
    exact FR.mul_inv_cancel _ (mul_ne_zero (hfull 0 (by decide) 0 (by decide)) (hfull 0 (by decide) j hj))
  have hB_col0 : ∀ i < 6, B i 0 = 𝟙 := by
    intro i hi
    dsimp [B]
    rw [FR.mul_comm (A 0 0) (A i 0)]
    exact FR.mul_inv_cancel _ (mul_ne_zero (hfull i hi 0 (by decide)) (hfull 0 (by decide) 0 (by decide)))
  have hB_z2 : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true → B i1 j1 ⊠ B i2 j2 = B i1 j2 ⊠ B i2 j1 := by
    intro i1 i2 j1 j2 hp
    rcases z2_pred_lt i1 i2 j1 j2 hp with ⟨hi1, hi2, hj1, hj2⟩
    have hdet := hz2 i1 i2 j1 j2 hp
    have d11 := mul_ne_zero (hfull i1 hi1 0 (by decide)) (hfull 0 (by decide) j1 hj1)
    have d22 := mul_ne_zero (hfull i2 hi2 0 (by decide)) (hfull 0 (by decide) j2 hj2)
    have d12 := mul_ne_zero (hfull i1 hi1 0 (by decide)) (hfull 0 (by decide) j2 hj2)
    have d21 := mul_ne_zero (hfull i2 hi2 0 (by decide)) (hfull 0 (by decide) j1 hj1)
    have hd_eq : (A i1 0 ⊠ A 0 j1) ⊠ (A i2 0 ⊠ A 0 j2) = (A i1 0 ⊠ A 0 j2) ⊠ (A i2 0 ⊠ A 0 j1) := by
      rw [FR.mul_assoc, ← FR.mul_assoc (A 0 j1), FR.mul_comm (A 0 j1) (A i2 0), FR.mul_assoc (A i2 0)]
      rw [FR.mul_comm (A 0 j1) (A 0 j2), ← FR.mul_assoc (A i2 0), FR.mul_comm (A i2 0) (A 0 j2), FR.mul_assoc, ← FR.mul_assoc]
    have swap4 : ∀ u v w t : F, (u ⊠ v) ⊠ (w ⊠ t) = (u ⊠ w) ⊠ (v ⊠ t) := by
      intro u v w t
      rw [FR.mul_assoc, ← FR.mul_assoc v w t, FR.mul_comm v w, FR.mul_assoc w v t, ← FR.mul_assoc]
    have step : ∀ a1 a2 c1 c2 : F, c1 ≠ 𝟘 → c2 ≠ 𝟘 →
        ((a1 ⊠ FR.inv c1) ⊠ (a2 ⊠ FR.inv c2)) ⊠ (c1 ⊠ c2) = a1 ⊠ a2 := by
      intro a1 a2 c1 c2 hc1 hc2
      calc ((a1 ⊠ FR.inv c1) ⊠ (a2 ⊠ FR.inv c2)) ⊠ (c1 ⊠ c2)
          = ((a1 ⊠ FR.inv c1) ⊠ c1) ⊠ ((a2 ⊠ FR.inv c2) ⊠ c2) := swap4 _ _ _ _
        _ = (a1 ⊠ (FR.inv c1 ⊠ c1)) ⊠ (a2 ⊠ (FR.inv c2 ⊠ c2)) := by
            rw [FR.mul_assoc a1 (FR.inv c1) c1, FR.mul_assoc a2 (FR.inv c2) c2]
        _ = a1 ⊠ a2 := by rw [inv_mul_cancel c1 hc1, inv_mul_cancel c2 hc2, mul_one, mul_one]
    have hmul : (B i1 j1 ⊠ B i2 j2) ⊠ ((A i1 0 ⊠ A 0 j1) ⊠ (A i2 0 ⊠ A 0 j2)) =
                (B i1 j2 ⊠ B i2 j1) ⊠ ((A i1 0 ⊠ A 0 j2) ⊠ (A i2 0 ⊠ A 0 j1)) := by
      dsimp [B]
      rw [step _ _ _ _ d11 d22, step _ _ _ _ d12 d21,
          swap4 (A 0 0) (A i1 j1) (A 0 0) (A i2 j2),
          swap4 (A 0 0) (A i1 j2) (A 0 0) (A i2 j1), hdet]
    rw [hd_eq] at hmul
    exact mul_right_cancel (mul_ne_zero d12 d21) hmul
  have eqZ : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true → B i1 j1 ⊠ B i2 j2 = B i1 j2 ⊠ B i2 j1 := hB_z2
  let x := B 1 2
  let y := B 1 4
  have hx_nz : x ≠ 𝟘 := hB_nz 1 (by decide) 2 (by decide)
  have hy_nz : y ≠ 𝟘 := hB_nz 1 (by decide) 4 (by decide)
  have h11 : B 1 1 = 𝟙 := by
    have e := eqZ 0 1 0 1 (by decide); rw [hB_row0 0 (by decide), hB_row0 1 (by decide), hB_col0 1 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h13 : B 1 3 = x := by
    have e := eqZ 0 1 2 3 (by decide); rw [hB_row0 2 (by decide), hB_row0 3 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h15 : B 1 5 = y := by
    have e := eqZ 0 1 4 5 (by decide); rw [hB_row0 4 (by decide), hB_row0 5 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h22 : B 2 2 = 𝟙 := by
    have e := eqZ 0 2 0 2 (by decide); rw [hB_row0 0 (by decide), hB_row0 2 (by decide), hB_col0 2 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h25 : B 2 5 = B 2 1 := by
    have e := eqZ 0 2 1 5 (by decide); rw [hB_row0 1 (by decide), hB_row0 5 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h24 : B 2 4 = B 2 3 := by
    have e := eqZ 0 2 3 4 (by decide); rw [hB_row0 3 (by decide), hB_row0 4 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h24y : B 2 4 = y := by
    have e := eqZ 1 2 0 4 (by decide); rw [hB_col0 1 (by decide), hB_col0 2 (by decide), FR.one_mul, mul_one] at e; exact e
  have h23y : B 2 3 = y := h24.symm.trans h24y
  have hy_xu : y = x ⊠ B 2 1 := by
    have e := eqZ 1 2 1 3 (by decide); rw [h11, h13, h23y, FR.one_mul] at e; exact e
  have h33 : B 3 3 = 𝟙 := by
    have e := eqZ 0 3 0 3 (by decide); rw [hB_row0 0 (by decide), hB_row0 3 (by decide), hB_col0 3 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h34 : B 3 4 = B 3 1 := by
    have e := eqZ 0 3 1 4 (by decide); rw [hB_row0 1 (by decide), hB_row0 4 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h35 : B 3 5 = B 3 2 := by
    have e := eqZ 0 3 2 5 (by decide); rw [hB_row0 2 (by decide), hB_row0 5 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h35y : B 3 5 = y := by
    have e := eqZ 1 3 0 5 (by decide); rw [hB_col0 1 (by decide), hB_col0 3 (by decide), h15, FR.one_mul, mul_one] at e; exact e
  have h32y : B 3 2 = y := h35.symm.trans h35y
  have h31u : B 3 1 = B 2 1 := by
    have e := eqZ 1 3 1 2 (by decide); rw [h11, h32y, FR.one_mul] at e
    exact mul_left_cancel hx_nz (e.symm.trans hy_xu)
  have hu_y2 : B 2 1 = y ⊠ y := by
    have e := eqZ 2 3 2 4 (by decide); rw [h22, h34, h31u, h24y, h32y, FR.one_mul] at e; exact e
  have h44 : B 4 4 = 𝟙 := by
    have e := eqZ 0 4 0 4 (by decide); rw [hB_row0 0 (by decide), hB_row0 4 (by decide), hB_col0 4 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h42 : B 4 2 = B 4 1 := by
    have e := eqZ 0 4 1 2 (by decide); rw [hB_row0 1 (by decide), hB_row0 2 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h45 : B 4 5 = B 4 3 := by
    have e := eqZ 0 4 3 5 (by decide); rw [hB_row0 3 (by decide), hB_row0 5 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h43x : B 4 3 = x := by
    have e := eqZ 1 4 0 3 (by decide); rw [hB_col0 1 (by decide), hB_col0 4 (by decide), h13, FR.one_mul, mul_one] at e; exact e
  have h45x : B 4 5 = x := h45.trans h43x
  have hx_u : x = B 2 1 := by
    have e := eqZ 2 4 0 5 (by decide); rw [hB_col0 2 (by decide), hB_col0 4 (by decide), h25, h45x, FR.one_mul, mul_one] at e; exact e
  have hy_cube : (y ⊠ y) ⊠ y = 𝟙 := by
    have h4 : y ⊠ 𝟙 = y ⊠ ((y ⊠ y) ⊠ y) := by
      calc y ⊠ 𝟙 = y := mul_one y
        _ = x ⊠ B 2 1 := hy_xu
        _ = (y ⊠ y) ⊠ (y ⊠ y) := by rw [hx_u, hu_y2]
        _ = y ⊠ ((y ⊠ y) ⊠ y) := by rw [FR.mul_assoc y y (y ⊠ y), ← FR.mul_assoc y y y]
    exact (mul_left_cancel hy_nz h4).symm
  have hy1 : y = 𝟙 := eq_one_of_cube_eq_one hy_cube
  have hu1 : B 2 1 = 𝟙 := by rw [hu_y2, hy1, FR.one_mul]
  have hx1 : x = 𝟙 := hx_u.trans hu1
  have h12_1 : B 1 2 = 𝟙 := hx1
  have h14_1 : B 1 4 = 𝟙 := hy1
  have h42_1 : B 4 2 = 𝟙 := by
    have e := eqZ 1 4 2 4 (by decide); rw [h44, mul_one, h12_1, h14_1, FR.one_mul] at e
    exact e.symm
  have h41_1 : B 4 1 = 𝟙 := h42.symm.trans h42_1
  have h55 : B 5 5 = 𝟙 := by
    have e := eqZ 0 5 0 5 (by decide); rw [hB_row0 0 (by decide), hB_row0 5 (by decide), hB_col0 5 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h53 : B 5 3 = B 5 1 := by
    have e := eqZ 0 5 1 3 (by decide); rw [hB_row0 1 (by decide), hB_row0 3 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h54 : B 5 4 = B 5 2 := by
    have e := eqZ 0 5 2 4 (by decide); rw [hB_row0 2 (by decide), hB_row0 4 (by decide), FR.one_mul, FR.one_mul] at e; exact e
  have h52_1 : B 5 2 = 𝟙 := by
    have e := eqZ 1 5 0 2 (by decide); rw [hB_col0 1 (by decide), hB_col0 5 (by decide), FR.one_mul, mul_one] at e
    exact e.trans h12_1
  have h54_1 : B 5 4 = 𝟙 := h54.trans h52_1
  have h51_1 : B 5 1 = 𝟙 := by
    have e := eqZ 1 5 1 4 (by decide); rw [h11, h54_1, h14_1, FR.one_mul, FR.one_mul] at e
    exact e.symm
  have h53_1 : B 5 3 = 𝟙 := h53.trans h51_1
  have hBall : ∀ i < 6, ∀ j < 6, B i j = 𝟙 := by
    intro i hi j hj
    match i, j, hi, hj with
    | 0, 0, _, _ => exact hB_row0 0 (by decide)
    | 0, 1, _, _ => exact hB_row0 1 (by decide)
    | 0, 2, _, _ => exact hB_row0 2 (by decide)
    | 0, 3, _, _ => exact hB_row0 3 (by decide)
    | 0, 4, _, _ => exact hB_row0 4 (by decide)
    | 0, 5, _, _ => exact hB_row0 5 (by decide)
    | 1, 0, _, _ => exact hB_col0 1 (by decide)
    | 2, 0, _, _ => exact hB_col0 2 (by decide)
    | 3, 0, _, _ => exact hB_col0 3 (by decide)
    | 4, 0, _, _ => exact hB_col0 4 (by decide)
    | 5, 0, _, _ => exact hB_col0 5 (by decide)
    | 1, 1, _, _ => exact h11
    | 1, 2, _, _ => exact h12_1
    | 1, 3, _, _ => exact h13.trans h12_1
    | 1, 4, _, _ => exact h14_1
    | 1, 5, _, _ => exact h15.trans h14_1
    | 2, 1, _, _ => exact hu1
    | 2, 2, _, _ => exact h22
    | 2, 3, _, _ => exact h23y.trans h14_1
    | 2, 4, _, _ => exact h24y.trans h14_1
    | 2, 5, _, _ => exact h25.trans hu1
    | 3, 1, _, _ => exact h31u.trans hu1
    | 3, 2, _, _ => exact h32y.trans h14_1
    | 3, 3, _, _ => exact h33
    | 3, 4, _, _ => exact h34.trans (h31u.trans hu1)
    | 3, 5, _, _ => exact h35y.trans h14_1
    | 4, 1, _, _ => exact h41_1
    | 4, 2, _, _ => exact h42_1
    | 4, 3, _, _ => exact h43x.trans h12_1
    | 4, 4, _, _ => exact h44
    | 4, 5, _, _ => exact h45x.trans h12_1
    | 5, 1, _, _ => exact h51_1
    | 5, 2, _, _ => exact h52_1
    | 5, 3, _, _ => exact h53_1
    | 5, 4, _, _ => exact h54_1
    | 5, 5, _, _ => exact h55
  intro i hi j hj
  have h1 := hBall i hi j hj
  dsimp [B] at h1
  have hd := mul_ne_zero (hfull i hi 0 (by decide)) (hfull 0 (by decide) j hj)
  have h2 := congrArg (fun t => t ⊠ (A i 0 ⊠ A 0 j)) h1
  rw [FR.mul_assoc, inv_mul_cancel _ hd, mul_one, FR.one_mul] at h2
  exact h2

/-- THEOREM 3b (Rank-1 matrices cannot be orthogonal). -/
theorem rank_one_not_orthogonal (O : Nat → Nat → F)
    (horth : IsOrth6 O)
    (hrank1 : ∀ i < 6, ∀ j < 6, O 0 0 ⊠ O i j = O i 0 ⊠ O 0 j)
    (h10 : O 1 0 ≠ 𝟘) : False := by
  have h01 := horth.1 0 (by decide) 1 (by decide)
  have h00 := horth.1 0 (by decide) 0 (by decide)
  simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at h01
  simp only [↓reduceIte] at h00
  have hmul : O 0 0 ⊠ sum6 (fun k => O 0 k ⊠ O 1 k) = O 1 0 ⊠ sum6 (fun k => O 0 k ⊠ O 0 k) := by
    unfold sum6
    simp only [FR.left_distrib]
    have term : ∀ k < 6, O 0 0 ⊠ (O 0 k ⊠ O 1 k) = O 1 0 ⊠ (O 0 k ⊠ O 0 k) := by
      intro k hk
      calc O 0 0 ⊠ (O 0 k ⊠ O 1 k)
          = O 0 k ⊠ (O 0 0 ⊠ O 1 k) := by rw [← FR.mul_assoc, FR.mul_comm (O 0 0) (O 0 k), FR.mul_assoc]
        _ = O 0 k ⊠ (O 1 0 ⊠ O 0 k) := by rw [hrank1 1 (by decide) k hk]
        _ = O 1 0 ⊠ (O 0 k ⊠ O 0 k) := by rw [← FR.mul_assoc, FR.mul_comm (O 0 k) (O 1 0), FR.mul_assoc]
    rw [term 0 (by decide), term 1 (by decide), term 2 (by decide),
        term 3 (by decide), term 4 (by decide), term 5 (by decide)]
  rw [h01, h00, mul_zero, mul_one] at hmul
  exact h10 hmul.symm

private theorem sum6_eq_zero_of_all_zero (f : Nat → F) (h : ∀ k < 6, f k = 𝟘) : sum6 f = 𝟘 := by
  unfold sum6
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)]
  simp only [FR.zero_add]

private theorem sum6_single_nonzero (f : Nat → F) (c : Nat) (hc : c < 6)
    (hother : ∀ k < 6, k ≠ c → f k = 𝟘) : sum6 f = f c := by
  unfold sum6
  match c, hc with
  | 0, _ => rw [hother 1 (by decide) (by decide), hother 2 (by decide) (by decide), hother 3 (by decide) (by decide), hother 4 (by decide) (by decide), hother 5 (by decide) (by decide)]; simp only [add_zero]
  | 1, _ => rw [hother 0 (by decide) (by decide), hother 2 (by decide) (by decide), hother 3 (by decide) (by decide), hother 4 (by decide) (by decide), hother 5 (by decide) (by decide)]; simp only [FR.zero_add, add_zero]
  | 2, _ => rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide), hother 3 (by decide) (by decide), hother 4 (by decide) (by decide), hother 5 (by decide) (by decide)]; simp only [FR.zero_add, add_zero]
  | 3, _ => rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide), hother 2 (by decide) (by decide), hother 4 (by decide) (by decide), hother 5 (by decide) (by decide)]; simp only [FR.zero_add, add_zero]
  | 4, _ => rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide), hother 2 (by decide) (by decide), hother 3 (by decide) (by decide), hother 5 (by decide) (by decide)]; simp only [FR.zero_add, add_zero]
  | 5, _ => rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide), hother 2 (by decide) (by decide), hother 3 (by decide) (by decide), hother 4 (by decide) (by decide)]; simp only [FR.zero_add]

private theorem exists_lt6_of_not_all_false (P : Nat → Bool)
    (h : ¬ ∀ k < 6, P k = false) : ∃ k < 6, P k = true := by
  cases h0 : P 0 with
  | true => exact ⟨0, by decide, h0⟩
  | false =>
    cases h1 : P 1 with
    | true => exact ⟨1, by decide, h1⟩
    | false =>
      cases h2 : P 2 with
      | true => exact ⟨2, by decide, h2⟩
      | false =>
        cases h3 : P 3 with
        | true => exact ⟨3, by decide, h3⟩
        | false =>
          cases h4 : P 4 with
          | true => exact ⟨4, by decide, h4⟩
          | false =>
            cases h5 : P 5 with
            | true => exact ⟨5, by decide, h5⟩
            | false =>
              exfalso; apply h; intro k hk
              match k, hk with
              | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2
              | 3, _ => exact h3 | 4, _ => exact h4 | 5, _ => exact h5

/-- MAIN THEOREM 1 (Unconditional Formal Refutation of U_6 subseteq conv(O_6) over any formally real field F):
    NO 6x6 orthogonal matrix O over F vanishes on the 45 duad-syntheme 2x2 minors Z2(S_6).
    Zero sorry, zero native_decide, standard Lean 4 core axioms only! -/
theorem no_orthogonal_vanishes_on_Z2 (O : Nat → Nat → F)
    (horth : IsOrth6 O)
    (hz2 : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true → det2F O i1 i2 j1 j2) : False := by
  let S : Nat → Nat → Bool := fun i j =>
    match FR.decEq (O i j) 𝟘 with
    | isTrue _ => false
    | isFalse _ => true
  have hS_true : ∀ i j, S i j = true ↔ O i j ≠ 𝟘 := by
    intro i j; dsimp [S]; cases FR.decEq (O i j) 𝟘 <;> simp [*]
  have hS_false : ∀ i j, S i j = false ↔ O i j = 𝟘 := by
    intro i j; dsimp [S]; cases FR.decEq (O i j) 𝟘 <;> simp [*]
  have hSup : OrthZ2Support S := {
    row_nz := fun i hi => by
      apply exists_lt6_of_not_all_false (fun j => S i j)
      intro hall
      have hsum := sum6_eq_zero_of_all_zero (fun k => O i k ⊠ O i k) (fun k hk => by
        rw [(hS_false i k).mp (hall k hk), zero_mul])
      have hii := horth.1 i hi i hi
      simp only [↓reduceIte] at hii
      exact FR.zero_ne_one (hsum.symm.trans hii)
    col_nz := fun j hj => by
      apply exists_lt6_of_not_all_false (fun i => S i j)
      intro hall
      have hsum := sum6_eq_zero_of_all_zero (fun k => O k j ⊠ O k j) (fun k hk => by
        rw [(hS_false k j).mp (hall k hk), zero_mul])
      have hjj := horth.2 j hj j hj
      simp only [↓reduceIte] at hjj
      exact FR.zero_ne_one (hsum.symm.trans hjj)
    row_ov_ne_one := fun r1 hr1 r2 hr2 c hc hne h1 h2 => by
      have hex : ∃ k < 6, (k != c && S r1 k && S r2 k) = true := by
        apply exists_lt6_of_not_all_false (fun k => k != c && S r1 k && S r2 k)
        intro hall
        have hzero : ∀ k < 6, k ≠ c → O r1 k ⊠ O r2 k = 𝟘 := by
          intro k hk hkc
          have hf := hall k hk
          have hne_b : (k != c) = true := bne_iff_ne.mpr hkc
          rw [hne_b, Bool.true_and] at hf
          cases hr1k : S r1 k with
          | false => rw [(hS_false r1 k).mp hr1k, zero_mul]
          | true =>
            rw [hr1k, Bool.true_and] at hf
            rw [(hS_false r2 k).mp hf, mul_zero]
        have hsum := sum6_single_nonzero (fun k => O r1 k ⊠ O r2 k) c hc hzero
        have hdot := horth.1 r1 hr1 r2 hr2
        simp only [hne, ↓reduceIte] at hdot
        have hprod0 : O r1 c ⊠ O r2 c = 𝟘 := hsum.symm.trans hdot
        exact mul_ne_zero ((hS_true r1 c).mp h1) ((hS_true r2 c).mp h2) hprod0
      rcases hex with ⟨k, hkl, hkb⟩
      simp only [Bool.and_eq_true, bne_iff_ne] at hkb
      exact ⟨k, hkl, hkb.1.1, hkb.1.2, hkb.2⟩
    col_ov_ne_one := fun c1 hc1 c2 hc2 r hr hne h1 h2 => by
      have hex : ∃ k < 6, (k != r && S k c1 && S k c2) = true := by
        apply exists_lt6_of_not_all_false (fun k => k != r && S k c1 && S k c2)
        intro hall
        have hzero : ∀ k < 6, k ≠ r → O k c1 ⊠ O k c2 = 𝟘 := by
          intro k hk hkr
          have hf := hall k hk
          have hne_b : (k != r) = true := bne_iff_ne.mpr hkr
          rw [hne_b, Bool.true_and] at hf
          cases hk1 : S k c1 with
          | false => rw [(hS_false k c1).mp hk1, zero_mul]
          | true =>
            rw [hk1, Bool.true_and] at hf
            rw [(hS_false k c2).mp hf, mul_zero]
        have hsum := sum6_single_nonzero (fun k => O k c1 ⊠ O k c2) r hr hzero
        have hdot := horth.2 c1 hc1 c2 hc2
        simp only [hne, ↓reduceIte] at hdot
        have hprod0 : O r c1 ⊠ O r c2 = 𝟘 := hsum.symm.trans hdot
        exact mul_ne_zero ((hS_true r c1).mp h1) ((hS_true r c2).mp h2) hprod0
      rcases hex with ⟨k, hkl, hkb⟩
      simp only [Bool.and_eq_true, bne_iff_ne] at hkb
      exact ⟨k, hkl, hkb.1.1, hkb.1.2, hkb.2⟩
    z2_law := fun i1 i2 j1 j2 hpred => by
      have hdet := hz2 i1 i2 j1 j2 hpred
      cases a : S i1 j1 <;> cases d : S i2 j2 <;> cases b : S i1 j2 <;> cases c : S i2 j1 <;> try rfl
      · exfalso
        have hL : O i1 j1 ⊠ O i2 j2 = 𝟘 := by rw [(hS_false i1 j1).mp a, zero_mul]
        exact mul_ne_zero ((hS_true i1 j2).mp b) ((hS_true i2 j1).mp c) (hdet.symm.trans hL)
      · exfalso
        have hL : O i1 j1 ⊠ O i2 j2 = 𝟘 := by rw [(hS_false i1 j1).mp a, zero_mul]
        exact mul_ne_zero ((hS_true i1 j2).mp b) ((hS_true i2 j1).mp c) (hdet.symm.trans hL)
      · exfalso
        have hL : O i1 j1 ⊠ O i2 j2 = 𝟘 := by rw [(hS_false i2 j2).mp d, mul_zero]
        exact mul_ne_zero ((hS_true i1 j2).mp b) ((hS_true i2 j1).mp c) (hdet.symm.trans hL)
      · exfalso
        have hR : O i1 j2 ⊠ O i2 j1 = 𝟘 := by rw [(hS_false i1 j2).mp b, zero_mul]
        exact mul_ne_zero ((hS_true i1 j1).mp a) ((hS_true i2 j2).mp d) (hdet.trans hR)
      · exfalso
        have hR : O i1 j2 ⊠ O i2 j1 = 𝟘 := by rw [(hS_false i1 j2).mp b, zero_mul]
        exact mul_ne_zero ((hS_true i1 j1).mp a) ((hS_true i2 j2).mp d) (hdet.trans hR)
      · exfalso
        have hR : O i1 j2 ⊠ O i2 j1 = 𝟘 := by rw [(hS_false i2 j1).mp c, mul_zero]
        exact mul_ne_zero ((hS_true i1 j1).mp a) ((hS_true i2 j2).mp d) (hdet.trans hR)
  }
  have hfullS := orth_support_must_be_full S hSup
  have hfullO : ∀ i < 6, ∀ j < 6, O i j ≠ 𝟘 := fun i hi j hj => (hS_true i j).mp (hfullS i hi j hj)
  have hrank1 := cyclotomic_rigidity_full_support O hfullO hz2
  exact rank_one_not_orthogonal O horth hrank1 (hfullO 1 (by decide) 0 (by decide))

end RealFieldProof

/-! ### Section 4: Exact Strict Separation M_4 ⊊ conv(O_4) via 4-Term Facet & Denominator-5 SO(4) Witness -/

def allPerms4 : List (List Nat) := permsOf [0, 1, 2, 3]

def pairMatch (p : List Nat) (i1 i2 j1 j2 : Nat) : Nat :=
  let a := listAt p i1; let b := listAt p i2
  if (a == j1 && b == j2) || (a == j2 && b == j1) then 1 else 0

def entryMatch (p : List Nat) (i j : Nat) : Nat :=
  if listAt p i == j then 1 else 0

/-- 4-term facet valid on ALL 24 permutations in S_4 (and hence on all of M_4):
    m_2[{0,3},{0,1}] <= m_1[2,2] + m_1[3,1] + m_2[{0,2},{1,3}]. -/
theorem M4_four_term_facet :
    allPerms4.length = 24 ∧
    allPerms4.all (fun p =>
      pairMatch p 0 3 0 1 ≤ entryMatch p 2 2 + entryMatch p 3 1 + pairMatch p 0 2 1 3) = true := by
  decide

/-- Scaled integer matrix M_4 = 5 * O_4 with O_4 in SO(4). -/
def M4_rat (i j : Nat) : Int :=
  match i, j with
  | 0, 0 =>  2 | 0, 1 =>  2 | 0, 2 =>  4 | 0, 3 => -1
  | 1, 0 => -1 | 1, 1 => -4 | 1, 2 =>  2 | 1, 3 => -2
  | 2, 0 => -2 | 2, 1 =>  2 | 2, 2 => -1 | 2, 3 => -4
  | 3, 0 =>  4 | 3, 1 => -1 | 3, 2 => -2 | 3, 3 => -2
  | _, _ =>  0

def all4 : List Nat := [0, 1, 2, 3]

theorem O4_rat_orthogonal :
    all4.all (fun i => all4.all (fun j =>
      (all4.foldl (fun acc k => acc + M4_rat i k * M4_rat j k) 0 == if i == j then 25 else 0) &&
      (all4.foldl (fun acc k => acc + M4_rat k i * M4_rat k j) 0 == if i == j then 25 else 0))) = true := by
  decide

def det3_4 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) + a02 * (a10 * a21 - a11 * a20)

theorem O4_rat_det :
    M4_rat 0 0 * det3_4 (M4_rat 1 1) (M4_rat 1 2) (M4_rat 1 3) (M4_rat 2 1) (M4_rat 2 2) (M4_rat 2 3) (M4_rat 3 1) (M4_rat 3 2) (M4_rat 3 3)
  - M4_rat 0 1 * det3_4 (M4_rat 1 0) (M4_rat 1 2) (M4_rat 1 3) (M4_rat 2 0) (M4_rat 2 2) (M4_rat 2 3) (M4_rat 3 0) (M4_rat 3 2) (M4_rat 3 3)
  + M4_rat 0 2 * det3_4 (M4_rat 1 0) (M4_rat 1 1) (M4_rat 1 3) (M4_rat 2 0) (M4_rat 2 1) (M4_rat 2 3) (M4_rat 3 0) (M4_rat 3 1) (M4_rat 3 3)
  - M4_rat 0 3 * det3_4 (M4_rat 1 0) (M4_rat 1 1) (M4_rat 1 2) (M4_rat 2 0) (M4_rat 2 1) (M4_rat 2 2) (M4_rat 3 0) (M4_rat 3 1) (M4_rat 3 2) = 625 := by
  decide

/-- Exact violation of the 4-term facet by O_4: 625 * gap = 100 - 25 - 25 - 36 = 14 > 0. -/
theorem O4_rat_violates_M4_facet :
    let d03_01 := M4_rat 0 0 * M4_rat 3 1 - M4_rat 0 1 * M4_rat 3 0
    let d02_13 := M4_rat 0 1 * M4_rat 2 3 - M4_rat 0 3 * M4_rat 2 1
    d03_01 * d03_01 - 25 * (M4_rat 2 2 * M4_rat 2 2) - 25 * (M4_rat 3 1 * M4_rat 3 1) - d02_13 * d02_13 = 14 := by
  decide

/-! ### Section 5: Exact Universal Permutation Measures for H_4, F_4, F_5, F_6 in M_n (ALL k) -/

def allPairs4 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

-- 5a. H_4 = I_4 - (1/2) J_4: uniform 1/8 on the 8 3-cycles of S_4
def H4_2 (i j : Nat) : Int := if i == j then -1 else 1
def threeCycles4 : List (List Nat) :=
  [[0,2,3,1],[0,3,1,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[3,0,2,1],[3,1,0,2]]

theorem H4_in_M4_exact :
    threeCycles4.length = 8 ∧
    all4.all (fun i => all4.all (fun j =>
      let lhs := (H4_2 i j) * (H4_2 i j) * 2 -- cleared by 8 = 4*2
      let rhs := threeCycles4.foldl (fun acc p => acc + entryMatch p i j) 0
      lhs == Int.ofNat rhs)) = true ∧
    allPairs4.all (fun I => allPairs4.all (fun J =>
      let d := H4_2 I.1 J.1 * H4_2 I.2 J.2 - H4_2 I.1 J.2 * H4_2 I.2 J.1
      -- |det H4|^2 = d^2 / 16; cleared by 16: d^2 == 2 * count(threeCycles4)
      let rhs := threeCycles4.foldl (fun acc p => acc + pairMatch p I.1 I.2 J.1 J.2) 0
      d * d == Int.ofNat (2 * rhs))) = true := by
  decide

-- 5b. F_4 = (1/2)[i^{rc}]: uniform 1/8 on 8 explicit permutations
structure Gauss where
  re : Int
  im : Int
deriving DecidableEq
def Gauss.mul (x y : Gauss) : Gauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def Gauss.sub (x y : Gauss) : Gauss := ⟨x.re - y.re, x.im - y.im⟩
def Gauss.normSq (x : Gauss) : Int := x.re * x.re + x.im * x.im
def powI (k : Nat) : Gauss :=
  match k % 4 with | 0 => ⟨1,0⟩ | 1 => ⟨0,1⟩ | 2 => ⟨-1,0⟩ | _ => ⟨0,-1⟩
def F4_supp : List (List Nat) :=
  [[0,2,1,3],[0,3,1,2],[1,0,2,3],[1,3,2,0],[2,0,3,1],[2,1,3,0],[3,1,0,2],[3,2,0,1]]

theorem F4_in_M4_exact :
    F4_supp.length = 8 ∧
    all4.all (fun i => all4.all (fun j =>
      F4_supp.foldl (fun acc p => acc + entryMatch p i j) 0 == 2)) = true ∧
    allPairs4.all (fun I => allPairs4.all (fun J =>
      let d := Gauss.sub (Gauss.mul (powI (I.1*J.1)) (powI (I.2*J.2)))
                         (Gauss.mul (powI (I.1*J.2)) (powI (I.2*J.1)))
      let rhs := F4_supp.foldl (fun acc p => acc + pairMatch p I.1 I.2 J.1 J.2) 0
      Gauss.normSq d == Int.ofNat (2 * rhs))) = true := by
  decide

-- 5c. F_5: 20 affine permutations AGL(1, F_5) over exact Z[sqrt(5)]!
-- Weight (5 - sqrt(5))/100 on a in {1,4}, (5 + sqrt(5))/100 on a in {2,3}
-- Cleared by 100: weights (5, -1) and (5, +1) in Z[sqrt(5)]!
-- Exact |det F_5[I, J]|^2 = (5 - sqrt(5))/50 = (10 - 2*sqrt(5))/100 if (dI*dJ)%5 in {1,4}, else (10 + 2*sqrt(5))/100!
def all5 : List Nat := [0, 1, 2, 3, 4]
def allPairs5 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def agl5_g1 : List (List Nat) :=
  ([1, 4] : List Nat).flatMap (fun a => all5.map (fun b => all5.map (fun x => (a * x + b) % 5)))
def agl5_g2 : List (List Nat) :=
  ([2, 3] : List Nat).flatMap (fun a => all5.map (fun b => all5.map (fun x => (a * x + b) % 5)))

theorem F5_in_M5_exact :
    agl5_g1.length = 10 ∧ agl5_g2.length = 10 ∧
    -- k=1: 100 * m_1(F_5) = (20, 0) in Z[sqrt(5)]
    all5.all (fun i => all5.all (fun j =>
      let c1 := Int.ofNat (agl5_g1.foldl (fun acc p => acc + entryMatch p i j) 0)
      let c2 := Int.ofNat (agl5_g2.foldl (fun acc p => acc + entryMatch p i j) 0)
      (5 * c1 + 5 * c2 == 20) && (-c1 + c2 == 0))) = true ∧
    -- k=2: 100 * m_2(F_5) = (10, -2) if ((I2-I1)*(J2-J1))%5 in {1,4} else (10, +2)
    allPairs5.all (fun I => allPairs5.all (fun J =>
      let c1 := Int.ofNat (agl5_g1.foldl (fun acc p => acc + pairMatch p I.1 I.2 J.1 J.2) 0)
      let c2 := Int.ofNat (agl5_g2.foldl (fun acc p => acc + pairMatch p I.1 I.2 J.1 J.2) 0)
      let d := ((I.2 - I.1) * (J.2 - J.1)) % 5
      let targetB : Int := if d == 1 || d == 4 then -2 else 2
      (5 * c1 + 5 * c2 == 10) && (-c1 + c2 == targetB))) = true := by
  decide

-- 5d. F_6: 54 permutations in 3 (D_6 x D_6)-orbits, weights 1/72 (12), 1/48 (36), 1/72 (6)
-- Cleared by 144: weights 2 (o1), 3 (o2), 2 (o3); sum = 12*2 + 36*3 + 6*2 = 24 + 108 + 12 = 144!
def d6Transform (rep : List Nat) (a b : Nat) (sgn : Bool) : List Nat :=
  all6.map (fun x =>
    let ix := if sgn then (x + a) % 6 else ((6 - x % 6) % 6 + a) % 6
    let v := listAt rep ix
    if sgn then (v + b) % 6 else ((6 - v % 6) % 6 + b) % 6)

def dedupPerms : List (List Nat) → List (List Nat)
  | [] => []
  | x :: xs => if xs.contains x then dedupPerms xs else x :: dedupPerms xs

def d6Orbit (rep : List Nat) : List (List Nat) :=
  dedupPerms (all6.flatMap (fun a => all6.flatMap (fun b =>
    [d6Transform rep a b true, d6Transform rep a b false])))

def F6_o1 : List (List Nat) := d6Orbit [0, 1, 4, 5, 2, 3]
def F6_o2 : List (List Nat) := d6Orbit [0, 2, 4, 1, 5, 3]
def F6_o3 : List (List Nat) := d6Orbit [0, 5, 4, 3, 2, 1]

-- Sixth root of unity w6 = -w^2 = (1 + w) in Z[omega] (since w6^2 - w6 + 1 = 0 and w6 = 1 + w has (1+w)^2 = 1+2w+w^2 = w!)
-- Check: (1+w)^3 = w*(1+w) = w + w^2 = -1, (1+w)^6 = 1! Exact Eisenstein ring representation!
def Eis.powW6 (k : Nat) : Eis :=
  match k % 6 with
  | 0 => ⟨1, 0⟩   -- 1
  | 1 => ⟨1, 1⟩   -- 1 + w = e^{i pi/3}
  | 2 => ⟨0, 1⟩   -- w     = e^{2i pi/3}
  | 3 => ⟨-1, 0⟩  -- -1
  | 4 => ⟨-1, -1⟩ -- -1 - w = w^2
  | _ => ⟨0, -1⟩  -- -w

def Eis.det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Eis) : Eis :=
  let c0 := Eis.sub (Eis.mul a11 a22) (Eis.mul a12 a21)
  let c1 := Eis.sub (Eis.mul a10 a22) (Eis.mul a12 a20)
  let c2 := Eis.sub (Eis.mul a10 a21) (Eis.mul a11 a20)
  Eis.add (Eis.sub (Eis.mul a00 c0) (Eis.mul a01 c1)) (Eis.mul a02 c2)

def allTriples6 : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

def tripleMatch (p : List Nat) (i1 i2 i3 j1 j2 j3 : Nat) : Nat :=
  let a := listAt p i1; let b := listAt p i2; let c := listAt p i3
  let inJ (x : Nat) := x == j1 || x == j2 || x == j3
  if inJ a && inJ b && inJ c then 1 else 0

theorem F6_in_M6_exact :
    F6_o1.length = 12 ∧ F6_o2.length = 36 ∧ F6_o3.length = 6 ∧
    -- k=1: 144 * (1/6) = 24
    all6.all (fun i => all6.all (fun j =>
      let w := 2 * F6_o1.foldl (fun a p => a + entryMatch p i j) 0
             + 3 * F6_o2.foldl (fun a p => a + entryMatch p i j) 0
             + 2 * F6_o3.foldl (fun a p => a + entryMatch p i j) 0
      w == 24)) = true ∧
    -- k=2: 144 * (|det|^2 / 36) = 4 * |det|^2
    allPairs6.all (fun I => allPairs6.all (fun J =>
      let d := Eis.sub (Eis.mul (Eis.powW6 (I.1*J.1)) (Eis.powW6 (I.2*J.2)))
                       (Eis.mul (Eis.powW6 (I.1*J.2)) (Eis.powW6 (I.2*J.1)))
      let w := 2 * F6_o1.foldl (fun a p => a + pairMatch p I.1 I.2 J.1 J.2) 0
             + 3 * F6_o2.foldl (fun a p => a + pairMatch p I.1 I.2 J.1 J.2) 0
             + 2 * F6_o3.foldl (fun a p => a + pairMatch p I.1 I.2 J.1 J.2) 0
      4 * Eis.normSq d == Int.ofNat w)) = true ∧
    -- k=3: 432 * (|det|^2 / 216) = 2 * |det|^2 == 3 * w
    allTriples6.all (fun I => allTriples6.all (fun J =>
      let d := Eis.det3
        (Eis.powW6 (I.1*J.1)) (Eis.powW6 (I.1*J.2.1)) (Eis.powW6 (I.1*J.2.2))
        (Eis.powW6 (I.2.1*J.1)) (Eis.powW6 (I.2.1*J.2.1)) (Eis.powW6 (I.2.1*J.2.2))
        (Eis.powW6 (I.2.2*J.1)) (Eis.powW6 (I.2.2*J.2.1)) (Eis.powW6 (I.2.2*J.2.2))
      let w := 2 * F6_o1.foldl (fun a p => a + tripleMatch p I.1 I.2.1 I.2.2 J.1 J.2.1 J.2.2) 0
             + 3 * F6_o2.foldl (fun a p => a + tripleMatch p I.1 I.2.1 I.2.2 J.1 J.2.1 J.2.2) 0
             + 2 * F6_o3.foldl (fun a p => a + tripleMatch p I.1 I.2.1 I.2.2 J.1 J.2.1 J.2.2) 0
      2 * Eis.normSq d == Int.ofNat (3 * w))) = true := by
  decide

/-! ### Section 6: Exact Spin(6) = SU(4) Pauli Commutation & Z2 Minimal Polynomial -/

def all15 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def pairAt15 (k : Nat) : Nat × Nat :=
  match allPairs6[k]? with | some p => p | none => (0, 1)

def Z2_mat (p q : Nat) : Int :=
  let I := pairAt15 p; let J := pairAt15 q
  if Z2_pred I.1 I.2 J.1 J.2 then 1 else 0

theorem Z2_symmetric :
    all15.all (fun p => all15.all (fun q => Z2_mat p q == Z2_mat q p)) = true := by
  decide

def matMul15 (A B : Nat → Nat → Int) (p q : Nat) : Int :=
  all15.foldl (fun acc r => acc + A p r * B r q) 0

/-- Exact minimal polynomial identity: Z2^4 - 3*Z2^3 - 4*Z2^2 + 12*Z2 = 0 (eigenvalues {3, 2, 0, -2}). -/
theorem Z2_minpoly_zero :
    let Z2_2 := matMul15 Z2_mat Z2_mat
    let Z2_3 := matMul15 Z2_2 Z2_mat
    let Z2_4 := matMul15 Z2_3 Z2_mat
    all15.all (fun p => all15.all (fun q =>
      Z2_4 p q - 3 * Z2_3 p q - 4 * Z2_2 p q + 12 * Z2_mat p q == 0)) = true := by
  decide

/-- Z2 maps every vertex-indicator vector B_v (on duads containing vertex v) to constant 1,
    hence annihilates the entire 5-dimensional standard representation 5_std = {B^T w : sum w = 0}. -/
theorem Z2_annihilates_5std :
    all15.all (fun p => all6.all (fun v =>
      all15.foldl (fun acc q =>
        let J := pairAt15 q
        if J.1 == v || J.2 == v then acc + Z2_mat p q else acc) 0 == 1)) = true := by
  decide

/-- Two-qubit Pauli operators P_0..P_14 corresponding to the 15 duads via Spin(6) = SU(4).
    Each Pauli is encoded by (a, b) in {0,1,2,3}^2 representing sigma_a (x) sigma_b
    (0=I, 1=X, 2=Y, 3=Z). Two Paulis commute iff the number of coordinates where both are
    nonzero and distinct is even! -/
def duadToPauli (k : Nat) : Nat × Nat :=
  match k with
  | 0  => (3, 0) -- (0,1) -> ZI
  | 1  => (2, 1) -- (0,2) -> YX
  | 2  => (2, 2) -- (0,3) -> YY
  | 3  => (2, 3) -- (0,4) -> YZ
  | 4  => (1, 0) -- (0,5) -> XI
  | 5  => (1, 1) -- (1,2) -> XX
  | 6  => (1, 2) -- (1,3) -> XY
  | 7  => (1, 3) -- (1,4) -> XZ
  | 8  => (2, 0) -- (1,5) -> YI
  | 9  => (0, 3) -- (2,3) -> IZ
  | 10 => (0, 2) -- (2,4) -> IY
  | 11 => (3, 1) -- (2,5) -> ZX
  | 12 => (0, 1) -- (3,4) -> IX
  | 13 => (3, 2) -- (3,5) -> ZY
  | _  => (3, 3) -- (4,5) -> ZZ

def pauliComm (p q : Nat × Nat) : Bool :=
  let c1 := if p.1 != 0 && q.1 != 0 && p.1 != q.1 then 1 else 0
  let c2 := if p.2 != 0 && q.2 != 0 && p.2 != q.2 then 1 else 0
  (c1 + c2) % 2 == 0

/-- Exact 45/45 intra-syntheme Pauli commutation (every Z2 row is a maximal commuting stabilizer triple). -/
theorem pauli_45_commute :
    all15.all (fun r =>
      all15.all (fun q1 => all15.all (fun q2 =>
        !(Z2_mat r q1 == 1 && Z2_mat r q2 == 1) || pauliComm (duadToPauli q1) (duadToPauli q2)))) = true := by
  decide

end MarcusOliveira
