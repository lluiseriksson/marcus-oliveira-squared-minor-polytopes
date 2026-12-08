/-
  MarcusOliveira.SupportCert
  Kernel-verified flat-bytecode DPLL refutation (0 sorry, 0 native_decide, standard core axioms only)
  proving Orthogonal Support Uniqueness for the 45 duad-syntheme pairs Z2(S_6).
-/
namespace MarcusOliveira

/-- Exponent matrix of Tao's isolated 6x6 complex Hadamard matrix S_6 (mod 3). -/
def S6_exp (i j : Nat) : Nat :=
  match i, j with
  | 0, _ => 0 | _, 0 => 0
  | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 2 | 1, 5 => 2
  | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 2 | 2, 5 => 1
  | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 1
  | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0
  | _, _ => 0

def Z2_pred (i1 i2 j1 j2 : Nat) : Bool :=
  (i1 < i2) && (i2 < 6) && (j1 < j2) && (j2 < 6) &&
  ((S6_exp i1 j1 + S6_exp i2 j2) % 3 == (S6_exp i1 j2 + S6_exp i2 j1) % 3)

def Z2_sym (i1 i2 j1 j2 : Nat) : Bool :=
  (i1 < 6) && (i2 < 6) && (j1 < 6) && (j2 < 6) && (i1 != i2) && (j1 != j2) &&
  ((S6_exp i1 j1 + S6_exp i2 j2) % 3 == (S6_exp i1 j2 + S6_exp i2 j1) % 3)

structure OrthZ2Support (S : Nat → Nat → Bool) : Prop where
  row_nz : ∀ i < 6, ∃ j < 6, S i j = true
  col_nz : ∀ j < 6, ∃ i < 6, S i j = true
  row_ov_ne_one : ∀ r1 < 6, ∀ r2 < 6, ∀ c < 6, r1 ≠ r2 → S r1 c = true → S r2 c = true →
    ∃ c' < 6, c' ≠ c ∧ S r1 c' = true ∧ S r2 c' = true
  col_ov_ne_one : ∀ c1 < 6, ∀ c2 < 6, ∀ r < 6, c1 ≠ c2 → S r c1 = true → S r c2 = true →
    ∃ r' < 6, r' ≠ r ∧ S r' c1 = true ∧ S r' c2 = true
  z2_law : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true →
    (S i1 j1 && S i2 j2) = (S i1 j2 && S i2 j1)

/-- Two generators of S_6 and their outer-automorphism images Phi(g) in Out(S_6). -/
def genL (g : Bool) (x : Nat) : Nat :=
  match g, x with
  | false, 0 => 1 | false, 1 => 0 | false, k => k
  | true,  0 => 1 | true,  1 => 2 | true,  2 => 3 | true,  3 => 4 | true,  4 => 5 | true, _ => 0

def genR (g : Bool) (x : Nat) : Nat :=
  match g, x with
  | false, 0 => 1 | false, 1 => 0 | false, 2 => 3 | false, 3 => 2 | false, 4 => 5 | false, _ => 4
  | true,  0 => 3 | true,  1 => 1 | true,  2 => 4 | true,  3 => 0 | true,  4 => 5 | true, _ => 2

def all6 : List Nat := [0, 1, 2, 3, 4, 5]
def allPairs6 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

def isBij6 (f : Nat → Nat) : Bool :=
  all6.all (fun x => f x < 6) &&
  all6.all (fun y => all6.any (fun x => f x == y)) &&
  all6.all (fun x1 => all6.all (fun x2 => (f x1 == f x2) == (x1 == x2)))

theorem gens_valid :
    ([false, true] : List Bool).all (fun g =>
      isBij6 (genL g) && isBij6 (genR g) &&
      allPairs6.all (fun I => allPairs6.all (fun J =>
        Z2_sym (genL g I.1) (genL g I.2) (genR g J.1) (genR g J.2) ==
        Z2_pred I.1 I.2 J.1 J.2))) = true := by
  decide

def applyWord (step : Bool → Nat → Nat) : List Bool → Nat → Nat
  | [], x => x
  | g :: gs, x => step g (applyWord step gs x)

def rcWord : Nat → Nat → List Bool
  | 0, 0 => []
  | 0, 1 => [true, true, true, true, true, false]
  | 0, 2 => [false, true]
  | 0, 3 => [false, true, false, true, false, true]
  | 0, 4 => [true, false, true, true, true, true, true]
  | 0, 5 => [false, true, false, true]
  | 1, 0 => [false, true, true, true, true, true, false]
  | 1, 1 => [false]
  | 1, 2 => [true, false, true, false, true]
  | 1, 3 => [true]
  | 1, 4 => [true, false, true]
  | 1, 5 => [false, true, false, true, true, true, true, true]
  | 2, 0 => [true, true]
  | 2, 1 => [true, false]
  | 2, 2 => [false, true, false, true, true, true, true, true, false]
  | 2, 3 => [true, false, true, true, true, true, true, false]
  | 2, 4 => [false, true, true, false, true]
  | 2, 5 => [true, true, false, true]
  | 3, 0 => [false, true, true, false]
  | 3, 1 => [true, true, false]
  | 3, 2 => [false, true, true, true]
  | 3, 3 => [true, true, true]
  | 3, 4 => [false, true, false, true, true, false, true]
  | 3, 5 => [true, false, true, true, false, true]
  | 4, 0 => [true, true, true, true]
  | 4, 1 => [true, true, true, false]
  | 4, 2 => [false, true, false, true, true, false]
  | 4, 3 => [true, false, true, true, false]
  | 4, 4 => [true, false, true, true, true]
  | 4, 5 => [false, true, false, true, true, true]
  | 5, 0 => [true, true, false, true, true, false]
  | 5, 1 => [true, true, true, true, false]
  | 5, 2 => [false, true, true, true, true, true]
  | 5, 3 => [true, true, true, true, true]
  | 5, 4 => [true, false, true, false, true, true, false]
  | 5, 5 => [true, true, false, true, true, true]
  | _, _ => []

theorem rcWord_hits :
    all6.all (fun r => all6.all (fun c =>
      applyWord genL (rcWord r c) 0 == r && applyWord genR (rcWord r c) 0 == c)) = true := by
  decide

structure Vec6 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat

def Vec6.get (v : Vec6) (i : Nat) : Nat :=
  match i with
  | 0 => v.r0 | 1 => v.r1 | 2 => v.r2 | 3 => v.r3 | 4 => v.r4 | _ => v.r5

def Vec6.upd (v : Vec6) (i val : Nat) : Vec6 :=
  match i with
  | 0 => { v with r0 := val } | 1 => { v with r1 := val }
  | 2 => { v with r2 := val } | 3 => { v with r3 := val }
  | 4 => { v with r4 := val } | _ => { v with r5 := val }

theorem Vec6.get_upd (v : Vec6) (i r val : Nat) (hi : i < 6) (hr : r < 6) :
    (v.upd i val).get r = if r == i then val else v.get r := by
  match i, r, hi, hr with
  | 0,0,_,_ | 0,1,_,_ | 0,2,_,_ | 0,3,_,_ | 0,4,_,_ | 0,5,_,_
  | 1,0,_,_ | 1,1,_,_ | 1,2,_,_ | 1,3,_,_ | 1,4,_,_ | 1,5,_,_
  | 2,0,_,_ | 2,1,_,_ | 2,2,_,_ | 2,3,_,_ | 2,4,_,_ | 2,5,_,_
  | 3,0,_,_ | 3,1,_,_ | 3,2,_,_ | 3,3,_,_ | 3,4,_,_ | 3,5,_,_
  | 4,0,_,_ | 4,1,_,_ | 4,2,_,_ | 4,3,_,_ | 4,4,_,_ | 4,5,_,_
  | 5,0,_,_ | 5,1,_,_ | 5,2,_,_ | 5,3,_,_ | 5,4,_,_ | 5,5,_,_ => rfl

structure PState where
  k0 : Vec6
  k1 : Vec6

def pow2_6 (j : Nat) : Nat :=
  match j with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32

def hasBit (m j : Nat) : Bool := (m / pow2_6 j) % 2 == 1
def setBit (m j : Nat) : Nat := if hasBit m j then m else m + pow2_6 j

def PState.get (st : PState) (i j : Nat) : Option Bool :=
  if hasBit (st.k0.get i) j then some false
  else if hasBit (st.k1.get i) j then some true
  else none

def PState.set (st : PState) (i j : Nat) (b : Bool) : PState :=
  match b with
  | false => { st with k0 := st.k0.upd i (setBit (st.k0.get i) j) }
  | true  => { st with k1 := st.k1.upd i (setBit (st.k1.get i) j) }

def PState.Valid (st : PState) : Prop :=
  ∀ i < 6, st.k0.get i < 64 ∧ st.k1.get i < 64

def PState.Models (st : PState) (S : Nat → Nat → Bool) : Prop :=
  ∀ i < 6, ∀ j < 6,
    (hasBit (st.k0.get i) j = true → S i j = false) ∧
    (hasBit (st.k1.get i) j = true → S i j = true)

theorem hasBit_setBit (m j j' : Nat) (hm : m < 64) (hj : j < 6) (hj' : j' < 6) :
    hasBit (setBit m j) j' = (if j' == j then true else hasBit m j') := by
  have h : ∀ (m : Fin 64) (j j' : Fin 6),
      hasBit (setBit m.val j.val) j'.val = (if j'.val == j.val then true else hasBit m.val j'.val) := by
    decide
  exact h ⟨m, hm⟩ ⟨j, hj⟩ ⟨j', hj'⟩

theorem setBit_lt64 (m j : Nat) (hm : m < 64) (hj : j < 6) : setBit m j < 64 := by
  have h : ∀ (m : Fin 64) (j : Fin 6), setBit m.val j.val < 64 := by decide
  exact h ⟨m, hm⟩ ⟨j, hj⟩

theorem PState.valid_set (st : PState) (hv : st.Valid) (i j : Nat) (hi : i < 6) (hj : j < 6) (b : Bool) :
    (st.set i j b).Valid := by
  intro r hr
  cases b with
  | false =>
    dsimp [PState.set]; rw [Vec6.get_upd _ _ _ _ hi hr]
    constructor
    · by_cases hri : (r == i)
      · simp [hri]; exact setBit_lt64 _ _ (hv i hi).1 hj
      · simp [hri]; exact (hv r hr).1
    · exact (hv r hr).2
  | true =>
    dsimp [PState.set]; rw [Vec6.get_upd _ _ _ _ hi hr]
    constructor
    · exact (hv r hr).1
    · by_cases hri : (r == i)
      · simp [hri]; exact setBit_lt64 _ _ (hv i hi).2 hj
      · simp [hri]; exact (hv r hr).2

theorem PState.models_set (st : PState) (hv : st.Valid) (S : Nat → Nat → Bool)
    (hm : st.Models S) (i j : Nat) (hi : i < 6) (hj : j < 6) (b : Bool) (hs : S i j = b) :
    (st.set i j b).Models S := by
  intro r hr c hc
  cases b with
  | false =>
    dsimp [PState.set]; rw [Vec6.get_upd _ _ _ _ hi hr]
    constructor
    · intro hb
      by_cases hri : (r == i)
      · simp only [hri, ↓reduceIte] at hb
        rw [hasBit_setBit _ _ _ (hv i hi).1 hj hc] at hb
        have er : r = i := eq_of_beq hri
        by_cases hcj : (c == j)
        · have ec : c = j := eq_of_beq hcj; rw [er, ec]; exact hs
        · simp only [hcj, Bool.false_eq_true, ↓reduceIte] at hb; rw [er]; exact (hm i hi c hc).1 hb
      · simp only [hri, Bool.false_eq_true, ↓reduceIte] at hb; exact (hm r hr c hc).1 hb
    · exact (hm r hr c hc).2
  | true =>
    dsimp [PState.set]; rw [Vec6.get_upd _ _ _ _ hi hr]
    constructor
    · exact (hm r hr c hc).1
    · intro hb
      by_cases hri : (r == i)
      · simp only [hri, ↓reduceIte] at hb
        rw [hasBit_setBit _ _ _ (hv i hi).2 hj hc] at hb
        have er : r = i := eq_of_beq hri
        by_cases hcj : (c == j)
        · have ec : c = j := eq_of_beq hcj; rw [er, ec]; exact hs
        · simp only [hcj, Bool.false_eq_true, ↓reduceIte] at hb; rw [er]; exact (hm i hi c hc).2 hb
      · simp only [hri, Bool.false_eq_true, ↓reduceIte] at hb; exact (hm r hr c hc).2 hb

def optProd (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def checkZ2Implies (st : PState) (i1 i2 j1 j2 ti tj : Nat) (val : Bool) : Bool :=
  Z2_pred i1 i2 j1 j2 &&
  let L := optProd (st.get i1 j1) (st.get i2 j2)
  let R := optProd (st.get i1 j2) (st.get i2 j1)
  match val with
  | true =>
    (L == some true && ((ti == i1 && tj == j2) || (ti == i2 && tj == j1))) ||
    (R == some true && ((ti == i1 && tj == j1) || (ti == i2 && tj == j2)))
  | false =>
    (L == some false && ((st.get i1 j2 == some true && ti == i2 && tj == j1) || (st.get i2 j1 == some true && ti == i1 && tj == j2))) ||
    (R == some false && ((st.get i1 j1 == some true && ti == i2 && tj == j2) || (st.get i2 j2 == some true && ti == i1 && tj == j1)))

def checkZ2Contra (st : PState) (i1 i2 j1 j2 : Nat) : Bool :=
  Z2_pred i1 i2 j1 j2 &&
  match optProd (st.get i1 j1) (st.get i2 j2), optProd (st.get i1 j2) (st.get i2 j1) with
  | some x, some y => x != y
  | _, _ => false

def checkCode : Nat → PState → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, st, w :: rest =>
    let op := w % 16
    let v := w / 16
    let a0 := v % 6; let v := v / 6
    let a1 := v % 6; let v := v / 6
    let a2 := v % 6; let v := v / 6
    let a3 := v % 6; let v := v / 6
    let a4 := v % 6; let v := v / 6
    let a5 := v % 6; let v := v / 6
    let a6 := v % 6
    match op with
    | 0 =>
      match checkCode fuel (st.set a0 a1 false) rest with
      | none => none
      | some rest1 => checkCode fuel (st.set a0 a1 true) rest1
    | 1 =>
      let val := a6 != 0
      if checkZ2Implies st a0 a1 a2 a3 a4 a5 val then
        checkCode fuel (st.set a4 a5 val) rest
      else none
    | 2 =>
      if all6.all (fun c => c == a1 || hasBit (st.k0.get a0) c) then
        checkCode fuel (st.set a0 a1 true) rest
      else none
    | 3 =>
      if all6.all (fun r => r == a0 || hasBit (st.k0.get r) a1) then
        checkCode fuel (st.set a0 a1 true) rest
      else none
    | 4 =>
      if (a0 != a1) && hasBit (st.k1.get a0) a2 && hasBit (st.k1.get a1) a2 &&
         all6.all (fun k => k == a2 || k == a3 || hasBit (st.k0.get a0) k || hasBit (st.k0.get a1) k) then
        checkCode fuel ((st.set a0 a3 true).set a1 a3 true) rest
      else none
    | 5 =>
      if (a0 != a1) && hasBit (st.k1.get a2) a0 && hasBit (st.k1.get a2) a1 &&
         all6.all (fun k => k == a2 || k == a3 || hasBit (st.k0.get k) a0 || hasBit (st.k0.get k) a1) then
        checkCode fuel ((st.set a3 a0 true).set a3 a1 true) rest
      else none
    | 6 =>
      if checkZ2Contra st a0 a1 a2 a3 then some rest else none
    | 7 =>
      if all6.all (fun c => hasBit (st.k0.get a0) c) then some rest else none
    | 8 =>
      if all6.all (fun r => hasBit (st.k0.get r) a0) then some rest else none
    | 9 =>
      if (a0 != a1) && hasBit (st.k1.get a0) a2 && hasBit (st.k1.get a1) a2 &&
         all6.all (fun k => k == a2 || hasBit (st.k0.get a0) k || hasBit (st.k0.get a1) k) then
        some rest
      else none
    | 10 =>
      if (a0 != a1) && hasBit (st.k1.get a2) a0 && hasBit (st.k1.get a2) a1 &&
         all6.all (fun k => k == a2 || hasBit (st.k0.get k) a0 || hasBit (st.k0.get k) a1) then
        some rest
      else none
    | _ => none

theorem mem_all6 : ∀ x < 6, x ∈ all6 := by
  intro x hx
  match x, hx with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide

theorem mem_allPairs6 (i1 i2 : Nat) (h1 : i1 < i2) (h2 : i2 < 6) : (i1, i2) ∈ allPairs6 := by
  have h : ∀ (a b : Fin 6), a.val < b.val → (a.val, b.val) ∈ allPairs6 := by decide
  exact h ⟨i1, Nat.lt_trans h1 h2⟩ ⟨i2, h2⟩ h1

theorem get_eq_some_sound (st : PState) (S : Nat → Nat → Bool) (hm : st.Models S)
    (i j : Nat) (hi : i < 6) (hj : j < 6) (b : Bool) (hg : st.get i j = some b) : S i j = b := by
  unfold PState.get at hg
  split at hg
  · next h0 => cases hg; exact (hm i hi j hj).1 h0
  · split at hg
    · next h1 => cases hg; exact (hm i hi j hj).2 h1
    · cases hg

theorem optProd_sound (st : PState) (S : Nat → Nat → Bool) (hm : st.Models S)
    (i1 j1 i2 j2 : Nat) (hi1 : i1 < 6) (hj1 : j1 < 6) (hi2 : i2 < 6) (hj2 : j2 < 6) (b : Bool)
    (hp : optProd (st.get i1 j1) (st.get i2 j2) = some b) :
    (S i1 j1 && S i2 j2) = b := by
  unfold optProd at hp
  cases h1 : st.get i1 j1 <;> cases h2 : st.get i2 j2 <;> rw [h1, h2] at hp
  · cases hp
  · next b2 => cases b2 <;> cases hp; rw [get_eq_some_sound st S hm i2 j2 hi2 hj2 false h2]; cases (S i1 j1) <;> rfl
  · next b1 => cases b1 <;> cases hp; rw [get_eq_some_sound st S hm i1 j1 hi1 hj1 false h1]; rfl
  · next b1 b2 =>
    have e1 := get_eq_some_sound st S hm i1 j1 hi1 hj1 b1 h1
    have e2 := get_eq_some_sound st S hm i2 j2 hi2 hj2 b2 h2
    rw [e1, e2]; cases b1 <;> cases b2 <;> cases hp <;> rfl

theorem z2_pred_lt (i1 i2 j1 j2 : Nat) (h : Z2_pred i1 i2 j1 j2 = true) :
    i1 < 6 ∧ i2 < 6 ∧ j1 < 6 ∧ j2 < 6 := by
  simp only [Z2_pred, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Nat.lt_trans h.1.1.1.1 h.1.1.1.2, h.1.1.1.2, Nat.lt_trans h.1.1.2 h.1.2, h.1.2⟩

theorem checkZ2Implies_sound (st : PState) (S : Nat → Nat → Bool)
    (hS : OrthZ2Support S) (hm : st.Models S)
    (i1 i2 j1 j2 ti tj : Nat) (val : Bool)
    (hc : checkZ2Implies st i1 i2 j1 j2 ti tj val = true) : S ti tj = val := by
  unfold checkZ2Implies at hc
  simp only [Bool.and_eq_true] at hc
  have hz := hc.1
  rcases z2_pred_lt i1 i2 j1 j2 hz with ⟨hi1, hi2, hj1, hj2⟩
  have hlaw := hS.z2_law i1 i2 j1 j2 hz
  have hrest := hc.2
  cases val with
  | true =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hL, (⟨hti, htj⟩ | ⟨hti, htj⟩)⟩ | ⟨hR, (⟨hti, htj⟩ | ⟨hti, htj⟩)⟩
    · rw [hti, htj]; rw [optProd_sound st S hm i1 j1 i2 j2 hi1 hj1 hi2 hj2 true hL] at hlaw
      exact (Bool.and_eq_true _ _ |>.mp hlaw.symm).1
    · rw [hti, htj]; rw [optProd_sound st S hm i1 j1 i2 j2 hi1 hj1 hi2 hj2 true hL] at hlaw
      exact (Bool.and_eq_true _ _ |>.mp hlaw.symm).2
    · rw [hti, htj]; rw [optProd_sound st S hm i1 j2 i2 j1 hi1 hj2 hi2 hj1 true hR] at hlaw
      exact (Bool.and_eq_true _ _ |>.mp hlaw).1
    · rw [hti, htj]; rw [optProd_sound st S hm i1 j2 i2 j1 hi1 hj2 hi2 hj1 true hR] at hlaw
      exact (Bool.and_eq_true _ _ |>.mp hlaw).2
  | false =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hL, (⟨⟨hb, hti⟩, htj⟩ | ⟨⟨hc2, hti⟩, htj⟩)⟩ | ⟨hR, (⟨⟨ha, hti⟩, htj⟩ | ⟨⟨hd, hti⟩, htj⟩)⟩
    · rw [hti, htj]
      rw [optProd_sound st S hm i1 j1 i2 j2 hi1 hj1 hi2 hj2 false hL,
          get_eq_some_sound st S hm i1 j2 hi1 hj2 true hb] at hlaw; simpa using hlaw.symm
    · rw [hti, htj]
      rw [optProd_sound st S hm i1 j1 i2 j2 hi1 hj1 hi2 hj2 false hL,
          get_eq_some_sound st S hm i2 j1 hi2 hj1 true hc2] at hlaw; simpa using hlaw.symm
    · rw [hti, htj]
      rw [optProd_sound st S hm i1 j2 i2 j1 hi1 hj2 hi2 hj1 false hR,
          get_eq_some_sound st S hm i1 j1 hi1 hj1 true ha] at hlaw; simpa using hlaw
    · rw [hti, htj]
      rw [optProd_sound st S hm i1 j2 i2 j1 hi1 hj2 hi2 hj1 false hR,
          get_eq_some_sound st S hm i2 j2 hi2 hj2 true hd] at hlaw; simpa using hlaw

theorem checkCode_sound (fuel : Nat) : ∀ (st : PState) (code rest : List Nat)
    (_hv : st.Valid) (S : Nat → Nat → Bool) (_hS : OrthZ2Support S) (_hm : st.Models S),
    checkCode fuel st code = some rest → False := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro st code rest hv S hS hm hc
    cases code with
    | nil => cases hc
    | cons w tl =>
      unfold checkCode at hc
      dsimp only at hc
      have ha0 : (w / 16) % 6 < 6 := Nat.mod_lt _ (by decide)
      have ha1 : (w / 16 / 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have ha2 : (w / 16 / 6 / 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have ha3 : (w / 16 / 6 / 6 / 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have ha4 : (w / 16 / 6 / 6 / 6 / 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      have ha5 : (w / 16 / 6 / 6 / 6 / 6 / 6) % 6 < 6 := Nat.mod_lt _ (by decide)
      split at hc
      · cases h0 : checkCode f (st.set ((w / 16) % 6) ((w / 16 / 6) % 6) false) tl with
        | none => rw [h0] at hc; cases hc
        | some r1 =>
          rw [h0] at hc
          cases hs : S ((w / 16) % 6) ((w / 16 / 6) % 6) with
          | false => exact ih _ tl r1 (st.valid_set hv _ _ ha0 ha1 false) S hS (st.models_set hv S hm _ _ ha0 ha1 false hs) h0
          | true  => exact ih _ r1 rest (st.valid_set hv _ _ ha0 ha1 true) S hS (st.models_set hv S hm _ _ ha0 ha1 true hs) hc
      · split at hc
        · next hchk =>
          have hsv := checkZ2Implies_sound st S hS hm _ _ _ _ _ _ _ hchk
          exact ih _ tl rest (st.valid_set hv _ _ ha4 ha5 _) S hS (st.models_set hv S hm _ _ ha4 ha5 _ hsv) hc
        · cases hc
      · split at hc
        · next hchk =>
          have hj : S ((w / 16) % 6) ((w / 16 / 6) % 6) = true := by
            rcases hS.row_nz _ ha0 with ⟨c, hcl, hsc⟩
            have hall := List.all_eq_true.mp hchk c (mem_all6 c hcl)
            simp only [Bool.or_eq_true, beq_iff_eq] at hall
            rcases hall with rfl | h0
            · exact hsc
            · rw [(hm _ ha0 c hcl).1 h0] at hsc; cases hsc
          exact ih _ tl rest (st.valid_set hv _ _ ha0 ha1 true) S hS (st.models_set hv S hm _ _ ha0 ha1 true hj) hc
        · cases hc
      · split at hc
        · next hchk =>
          have hi : S ((w / 16) % 6) ((w / 16 / 6) % 6) = true := by
            rcases hS.col_nz _ ha1 with ⟨r, hrl, hsr⟩
            have hall := List.all_eq_true.mp hchk r (mem_all6 r hrl)
            simp only [Bool.or_eq_true, beq_iff_eq] at hall
            rcases hall with rfl | h0
            · exact hsr
            · rw [(hm r hrl _ ha1).1 h0] at hsr; cases hsr
          exact ih _ tl rest (st.valid_set hv _ _ ha0 ha1 true) S hS (st.models_set hv S hm _ _ ha0 ha1 true hi) hc
        · cases hc
      · split at hc
        · next hchk =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hchk
          have h1 := (hm _ ha0 _ ha2).2 hchk.1.1.2
          have h2 := (hm _ ha1 _ ha2).2 hchk.1.2
          rcases hS.row_ov_ne_one _ ha0 _ ha1 _ ha2 hchk.1.1.1 h1 h2 with ⟨k, hkl, hkne, hk1, hk2⟩
          have hall := List.all_eq_true.mp hchk.2 k (mem_all6 k hkl)
          simp only [Bool.or_eq_true, beq_iff_eq] at hall
          have hkn : k = (w / 16 / 6 / 6 / 6) % 6 := by
            rcases hall with ((rfl | rfl) | h01) | h02
            · exact absurd rfl hkne
            · rfl
            · rw [(hm _ ha0 k hkl).1 h01] at hk1; cases hk1
            · rw [(hm _ ha1 k hkl).1 h02] at hk2; cases hk2
          rw [hkn] at hk1 hk2
          let st1 := st.set ((w / 16) % 6) ((w / 16 / 6 / 6 / 6) % 6) true
          have hv1 : st1.Valid := st.valid_set hv _ _ ha0 ha3 true
          have hm1 : st1.Models S := st.models_set hv S hm _ _ ha0 ha3 true hk1
          exact ih (st1.set _ _ true) tl rest (st1.valid_set hv1 _ _ ha1 ha3 true) S hS (st1.models_set hv1 S hm1 _ _ ha1 ha3 true hk2) hc
        · cases hc
      · split at hc
        · next hchk =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hchk
          have h1 := (hm _ ha2 _ ha0).2 hchk.1.1.2
          have h2 := (hm _ ha2 _ ha1).2 hchk.1.2
          rcases hS.col_ov_ne_one _ ha0 _ ha1 _ ha2 hchk.1.1.1 h1 h2 with ⟨k, hkl, hkne, hk1, hk2⟩
          have hall := List.all_eq_true.mp hchk.2 k (mem_all6 k hkl)
          simp only [Bool.or_eq_true, beq_iff_eq] at hall
          have hkn : k = (w / 16 / 6 / 6 / 6) % 6 := by
            rcases hall with ((rfl | rfl) | h01) | h02
            · exact absurd rfl hkne
            · rfl
            · rw [(hm k hkl _ ha0).1 h01] at hk1; cases hk1
            · rw [(hm k hkl _ ha1).1 h02] at hk2; cases hk2
          rw [hkn] at hk1 hk2
          let st1 := st.set ((w / 16 / 6 / 6 / 6) % 6) ((w / 16) % 6) true
          have hv1 : st1.Valid := st.valid_set hv _ _ ha3 ha0 true
          have hm1 : st1.Models S := st.models_set hv S hm _ _ ha3 ha0 true hk1
          exact ih (st1.set _ _ true) tl rest (st1.valid_set hv1 _ _ ha3 ha1 true) S hS (st1.models_set hv1 S hm1 _ _ ha3 ha1 true hk2) hc
        · cases hc
      · split at hc
        · next hchk =>
          unfold checkZ2Contra at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases z2_pred_lt _ _ _ _ hchk.1 with ⟨hi1, hi2, hj1, hj2⟩
          have hlaw := hS.z2_law _ _ _ _ hchk.1
          have hc2 := hchk.2
          cases hL : optProd (st.get _ _) (st.get _ _) <;> cases hR : optProd (st.get _ _) (st.get _ _) <;> rw [hL, hR] at hc2
          · cases hc2
          · cases hc2
          · cases hc2
          · next x y =>
            rw [optProd_sound st S hm _ _ _ _ hi1 hj1 hi2 hj2 x hL,
                optProd_sound st S hm _ _ _ _ hi1 hj2 hi2 hj1 y hR] at hlaw
            rw [hlaw] at hc2; simp at hc2
        · cases hc
      · split at hc
        · next hchk =>
          rcases hS.row_nz _ ha0 with ⟨c, hcl, hsc⟩
          rw [(hm _ ha0 c hcl).1 (List.all_eq_true.mp hchk c (mem_all6 c hcl))] at hsc; cases hsc
        · cases hc
      · split at hc
        · next hchk =>
          rcases hS.col_nz _ ha0 with ⟨r, hrl, hsr⟩
          rw [(hm r hrl _ ha0).1 (List.all_eq_true.mp hchk r (mem_all6 r hrl))] at hsr; cases hsr
        · cases hc
      · split at hc
        · next hchk =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hchk
          have h1 := (hm _ ha0 _ ha2).2 hchk.1.1.2
          have h2 := (hm _ ha1 _ ha2).2 hchk.1.2
          rcases hS.row_ov_ne_one _ ha0 _ ha1 _ ha2 hchk.1.1.1 h1 h2 with ⟨k, hkl, hkne, hk1, hk2⟩
          have hall := List.all_eq_true.mp hchk.2 k (mem_all6 k hkl)
          simp only [Bool.or_eq_true, beq_iff_eq] at hall
          rcases hall with (rfl | h01) | h02
          · exact absurd rfl hkne
          · rw [(hm _ ha0 k hkl).1 h01] at hk1; cases hk1
          · rw [(hm _ ha1 k hkl).1 h02] at hk2; cases hk2
        · cases hc
      · split at hc
        · next hchk =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hchk
          have h1 := (hm _ ha2 _ ha0).2 hchk.1.1.2
          have h2 := (hm _ ha2 _ ha1).2 hchk.1.2
          rcases hS.col_ov_ne_one _ ha0 _ ha1 _ ha2 hchk.1.1.1 h1 h2 with ⟨k, hkl, hkne, hk1, hk2⟩
          have hall := List.all_eq_true.mp hchk.2 k (mem_all6 k hkl)
          simp only [Bool.or_eq_true, beq_iff_eq] at hall
          rcases hall with (rfl | h01) | h02
          · exact absurd rfl hkne
          · rw [(hm k hkl _ ha0).1 h01] at hk1; cases hk1
          · rw [(hm k hkl _ ha1).1 h02] at hk2; cases hk2
        · cases hc
      · cases hc

def initState00 : PState :=
  { k0 := ⟨1, 0, 0, 0, 0, 0⟩, k1 := ⟨0, 0, 0, 0, 0, 0⟩ }

def rcChunk0 : List Nat := [96, 192, 288, 384, 482, 538081, 183937, 329761, 475585, 121441, 496, 512, 528, 544, 560, 16, 112, 144, 224, 64, 368, 208, 306, 575729, 48, 35, 338, 2041, 339121, 615697, 275, 447505, 160, 179, 450, 3098, 553953, 451, 2714, 595985, 256, 162, 553953, 446833, 48, 35, 434, 409841, 323, 1450, 615697, 435, 2122, 426657, 69553, 35, 1561, 52353, 596705, 51, 339121, 615697, 162, 553953, 446833, 322, 435, 2249, 404753, 232097, 210, 163, 2410, 575169, 236097, 163, 553953, 446833, 50, 339121, 615697, 451, 2714, 277361, 45249, 306, 575729, 93713, 51, 1834, 425873, 616241, 144, 304, 368, 339, 218737, 364561, 178, 1081]
def rcChunk1 : List Nat := [52353, 596705, 224, 418, 222177, 48, 67, 232097, 336, 434, 2633, 364561, 2265, 339121, 66, 441, 575169, 236097, 419, 1578, 575729, 93713, 18165, 52353, 298305, 596705, 51, 418, 222177, 339121, 71, 277361, 45249, 11252, 575729, 93713, 218737, 364561, 51, 1834, 553169, 359921, 112, 48, 304, 32, 224, 322, 343713, 211, 778, 575169, 236097, 336, 146, 277361, 320, 371, 596705, 467, 3322, 343713, 1482, 218737, 147, 2042, 190401, 487809, 7124, 595985, 575169, 236097, 163, 338, 467, 11382, 575729, 93713, 7781, 190401, 343713, 487809, 338, 2041, 339121, 615697, 10676, 575729, 93713, 218737, 450, 284945, 493025, 227, 178, 8006, 425873, 616241, 32, 226]
def rcChunk2 : List Nat := [575169, 236097, 451, 370, 284945, 16102, 190401, 487809, 178, 7124, 1081, 413489, 559233, 205009, 350753, 3369, 163409, 59169, 579889, 3273, 38321, 434049, 3177, 288209, 3081, 2985, 430465, 201313, 97153, 367969, 416, 464, 400, 662497, 432, 480, 448, 16, 112, 128, 336, 80, 256, 208, 306, 745265, 224, 243, 488977, 178, 702673, 32, 51, 514, 1930, 722721, 515, 1642, 468129, 236097, 163, 370, 2233, 682193, 224, 34, 722721, 487809, 176, 163, 562, 413489, 355, 2618, 702673, 563, 3386, 468129, 236097, 163, 1369, 69553, 744737, 35, 722721, 487809, 178, 298305, 702673, 242, 515, 1593, 276977, 211361, 306, 179, 2986, 682881, 218737, 179]
def rcChunk3 : List Nat := [298305, 702673, 34, 722721, 487809, 563, 3386, 405137, 65985, 210, 682193, 111089, 35, 1258, 318833, 723281, 128, 208, 256, 227, 468129, 236097, 162, 985, 69553, 744737, 512, 531, 246481, 32, 83, 226, 1577, 487809, 82, 521, 454785, 530, 3209, 682193, 111089, 14613, 69553, 446833, 744737, 35, 530, 487809, 246481, 87, 405137, 65985, 7700, 682193, 111089, 468129, 236097, 35, 1258, 701873, 466961, 112, 32, 208, 48, 336, 242, 488977, 307, 874, 682881, 218737, 224, 130, 405137, 240, 259, 744737, 547, 2826, 488977, 2058, 236097, 131, 1370, 169665, 339121, 10676, 745265, 682881, 218737, 179, 226, 546, 8006, 682193, 111089, 11141, 169665, 339121]
def rcChunk4 : List Nat := [488977, 226, 1369, 722721, 487809, 7124, 682193, 111089, 236097, 562, 413489, 350753, 339, 162, 11382, 318833, 723281, 128, 17957, 276977, 298305, 211361, 259, 69553, 744737, 338, 515, 19334, 405137, 65985, 338, 682881, 218737, 258, 563, 18982, 284945, 180705, 704305, 493025, 2697, 183937, 329761, 475585, 121441, 14373, 163409, 284945, 59169, 704305, 493025, 304, 18, 339, 682881, 218737, 179, 226, 8006, 745265, 178, 298305, 514, 259, 3081, 409841, 305601, 118033, 19876, 183937, 329761, 475585, 38321, 246481, 208, 114, 259, 723281, 69553, 600625, 744737, 35, 370, 10886, 682193, 595985, 725041, 34, 487809, 339, 562, 3369, 55505, 242993, 19684, 183937, 329761, 475585, 121441, 16]
def rcChunk5 : List Nat := [79793, 8, 11333, 11429, 305601, 339121, 514, 211, 3081, 683649, 20068, 183937, 329761, 475585, 121441, 76561, 350753, 32, 19, 226, 661457, 701873, 413489, 575169, 236097, 338, 538081, 160049, 218737, 24, 532433, 160049, 722721, 487809, 662497, 413489, 339, 218737, 179, 450, 2697, 19780, 183937, 329761, 475585, 121441, 454785, 222177, 32, 34769, 51, 660401, 339121, 615697, 538081, 288209, 745857, 227, 1578, 722721, 487809, 307, 575729, 745265, 621441, 178, 4997, 1018, 281185, 72865, 239521, 416, 320, 544, 352, 128, 64, 32, 496, 480, 336, 272, 368, 432, 528, 512, 226, 563, 413489, 205009, 350753, 242, 1481, 621441, 144, 242, 152945, 163, 107681, 19]
def rcChunk6 : List Nat := [562, 3401, 512353, 744145, 82, 211361, 400, 451, 16, 112, 306, 1833, 318833, 889, 505, 347153, 450, 2713, 38321, 600625, 83, 211361, 258, 533777, 744737, 384, 467, 3274, 201313, 115, 442, 409841, 305601, 118033, 19, 514, 701873, 621441, 562, 3401, 323089, 596705, 16036, 201313, 160049, 683649, 163, 226, 575169, 107681, 19, 530, 17590, 513121, 28145, 83, 3082, 682881, 218737, 226, 15844, 201313, 367969, 15302, 538081, 329761, 121441, 19, 701873, 359921, 17813, 413489, 205009, 350753, 596705, 227, 162, 575169, 446833, 55, 308945, 225617, 514, 3097, 532433, 190401, 487809, 384, 16, 112, 163, 661073, 446833, 107681, 306, 1833, 318833, 616241, 432, 451]
def rcChunk7 : List Nat := [704305, 338, 2025, 409841, 305601, 118033, 256, 275, 447505, 160, 450, 2745, 661073, 985, 744737, 274, 1705, 701873, 359921, 17492, 308945, 225617, 454785, 621441, 115, 682, 662497, 367969, 10805, 409841, 305601, 682881, 218737, 118033, 115, 318833, 616241, 259, 562, 18982, 511873, 404753, 681249, 318385, 224, 34, 425, 661457, 575169, 336, 528, 146, 45249, 744145, 483, 538, 38321, 600625, 112, 402, 641761, 55505, 347153, 144, 163, 2410, 744145, 2234, 616241, 403, 986, 534257, 218737, 364561, 19300, 121441, 38321, 600625, 114, 467, 14902, 640129, 405137, 595425, 360513, 336, 384, 368, 112, 32, 512, 144, 224, 256, 243, 90289, 162, 1001, 533777, 744737]
def rcChunk8 : List Nat := [16, 498, 225617, 64, 83, 574225, 467, 3274, 318385, 2506, 701873, 499, 1066, 661457, 575169, 15189, 533777, 107681, 744737, 18, 467, 531, 17590, 744145, 7812, 661457, 575169, 90289, 531, 2234, 100641, 621441, 12021, 38321, 744145, 83, 574225, 211361, 258, 403, 15382, 532433, 190401, 15077, 661073, 681249, 318385, 107681, 18, 217, 318833, 616241, 400, 435, 305601, 118033, 259, 562, 205009, 18982, 55505, 347153, 227, 18068, 1370, 662321, 52353, 323089, 2217, 662497, 201313, 97153, 17717, 160049, 52353, 683649, 323089, 16, 83, 402, 2409, 701873, 434, 563, 2601, 534257, 682881, 218737, 15844, 662497, 201313, 97153, 305601, 118033, 258, 744737, 531, 2266, 641473, 302241]
def rcChunk9 : List Nat := [15940, 662497, 201313, 97153, 367969, 31505, 180705, 704305, 112, 163, 2618, 318833, 616241, 493025, 259, 2634, 1387969, 1222081, 121441, 302241, 183937, 329761, 32, 514, 3081, 532433, 190401, 1427745, 847137, 487809, 621441, 3081, 513409, 19204, 538081, 183937, 329761, 121441, 156305, 621441, 32, 100641, 19, 701873, 466961, 359921, 454785, 343713, 227, 1482, 190401, 487809, 163, 661073, 446833, 15461, 2810, 1259905, 1176961, 201313, 97153, 367969, 128, 156305, 222177, 24, 640129, 724417, 662497, 112, 405137, 15285, 15381, 31505, 446833, 704305, 107681, 35, 402, 2409, 1151633, 318833, 616241, 745265, 15652, 347153, 227, 1370, 48577, 215233, 304, 128, 64, 288, 320, 352, 400, 208, 464, 272]
def rcChunk10 : List Nat := [240, 703009, 496, 416, 224, 514, 454785, 371, 596705, 384, 435, 725041, 118033, 258, 1545, 201313, 426, 575169, 236097, 18628, 121441, 454785, 371, 596705, 387, 426, 34769, 745857, 114, 723281, 480, 515, 1706, 121441, 51, 7429, 1701, 201313, 575169, 454785, 236097, 339121, 371, 450, 2697, 517345, 308945, 79793, 496433, 339, 682881, 418, 34769, 745857, 83, 639841, 574225, 112, 144, 179, 2986, 2042, 723281, 1082, 152945, 488977, 339, 2058, 513121, 28145, 18916, 121441, 559233, 51, 660401, 339121, 724001, 114, 450, 318833, 704305, 205009, 447505, 493025, 56, 1259617, 1114465, 28145, 160049, 498, 19686, 595985, 18532, 517345, 121441, 616801, 496433, 339, 682881, 364561]
def rcChunk11 : List Nat := [308945, 418, 34769, 79793, 326337, 745857, 8, 451313, 371, 662321, 323089, 596705, 641761, 703009, 347153, 546, 163409, 242993, 579889, 371489, 147, 512353, 616801, 277361, 744145, 16, 48, 83, 3178, 1834, 553169, 970, 641473, 31505, 302241, 198001, 703009, 272, 616801, 208, 112, 179, 533297, 498, 517345, 79793, 496433, 83, 2986, 318833, 723281, 48, 83, 574225, 338, 2169, 660401, 339121, 416, 514, 454785, 384, 400, 432, 451, 2746, 118033, 2122, 242993, 986, 426, 745857, 515, 1706, 682193, 111089, 51, 418, 15076, 2505, 15460, 662497, 1343201, 1239521, 9604, 69553, 83, 3082, 513409, 616801, 156305, 114561, 224, 343713, 240, 703009, 208, 16, 51, 660401]
def rcChunk12 : List Nat := [402, 641761, 451313, 242993, 147, 1834, 553169, 466961, 359921, 448, 546, 579889, 403, 970, 493025, 144, 179, 533297, 480, 496, 512, 544, 563, 3386, 579889, 2858, 454785, 1690, 79793, 1066, 522, 744145, 178, 1113, 682193, 194417, 595985, 179, 18532, 538081, 475585, 79793, 496433, 19, 546, 3273, 554433, 18724, 538081, 475585, 1429377, 1201281, 3081, 236097, 147, 18628, 538081, 475585, 277361, 343713, 744145, 12053, 1076257, 661457, 38321, 51, 23, 281185, 72865, 239521, 384, 554881, 616801, 480, 703009, 724417, 224, 16, 83, 425601, 574225, 514, 454785, 112, 147, 467569, 744145, 17605, 662321, 323089, 596705, 402, 258, 1545, 318833, 146, 889, 466961, 359921, 10693]
def rcChunk13 : List Nat := [152945, 534257, 682881, 488977, 147, 322, 1929, 661457, 575169, 11716, 156305, 114561, 19, 147, 466961, 359921, 343713, 744145, 450, 370, 515, 2217, 538081, 121441, 19, 701873, 466961, 359921, 329761, 724417, 7237, 7429, 156305, 661457, 575169, 454785, 343713, 147, 450, 744145, 493025, 87, 201313, 115, 425873, 318833, 723281, 616241, 554881, 703009, 367969, 14149, 14245, 641473, 31505, 533777, 302241, 744737, 493025, 83, 514, 662497, 454785, 574225, 55, 511873, 616801, 681249, 232097, 240, 703009, 208, 224, 288, 16, 256, 480, 112, 147, 467569, 744145, 544, 499, 79793, 496433, 320, 418, 339, 2042, 114561, 274, 1641, 579889, 371489, 2794, 425873, 723281, 418, 745857, 499]
def rcChunk14 : List Nat := [1082, 538081, 475585, 121441, 17797, 559233, 205009, 447505, 724001, 115, 322, 11158, 533777, 426657, 69553, 418, 18820, 19781, 20069, 475585, 17766, 553169, 466961, 359921, 322, 156305, 343713, 114561, 147, 744145, 370, 2249, 554881, 72865, 322, 1929, 661457, 575169, 11716, 554881, 72865, 156305, 114561, 147, 467569, 744145, 724417, 343713, 483, 522, 384865, 194417, 115, 18532, 794, 816049, 1085617, 383905, 18724, 18820, 538081, 475585, 121441, 163409, 434049, 147, 1834, 640129, 703009, 65985, 595425, 272, 616801, 208, 224, 384, 240, 288, 256, 16, 320, 512, 112, 416, 432, 403, 451313, 242993, 146, 905, 725041, 118033, 67, 232097, 400, 498, 496433, 562, 3385, 451313]
def rcChunk15 : List Nat := [2617, 745857, 11925, 467569, 725041, 118033, 67, 499, 496433, 232097, 339, 87, 723281, 14612, 451313, 242993, 745857, 499, 1082, 454785, 100641, 83, 574225, 146, 905, 156305, 114561, 67, 681249, 232097, 11829, 534257, 467569, 744145, 498, 370, 2249, 553169, 466961, 400, 435, 725041, 118033, 66, 409, 451313, 242993, 970, 533777, 426657, 744737, 1545, 554881, 724417, 239521, 14149, 31505, 533777, 426657, 198001, 744737, 435, 118033, 67, 370, 2217, 152945, 554433, 90289, 488977, 11812, 724417, 239521, 534257, 682881, 435, 2154, 662497, 201313, 97153, 10789, 152945, 554433, 725041, 118033, 488977, 19, 430465, 466961, 258, 1545, 661457, 236097, 11733, 512353, 152945, 90289, 467569, 744145, 488977]
def rcChunk16 : List Nat := [82, 11716, 11812, 554881, 724417, 534257, 575169, 682881, 343713, 10886, 384865, 111089, 15076, 662497, 430465, 201313, 97153, 682193, 451313, 347153, 242993, 19, 778, 1044801, 982593, 86945, 384673, 15172, 15460, 662497, 430465, 201313, 34769, 468129, 83, 2986, 1131361, 1027681, 72865, 239521, 16, 93713, 111089, 8, 553169, 701873, 112, 177041, 194417, 24, 723281, 616241, 682, 24289, 32, 512, 48, 432, 384, 304, 240, 480, 112, 144, 192, 339649, 176, 488353, 128, 288, 400, 208, 498, 308945, 225617, 275, 447505, 724001, 530, 3193, 595985, 111089, 67, 336, 530, 434049, 355, 2602, 218737, 364561, 416, 467, 472289, 224, 322, 2057, 661457, 1369, 745857, 466]
def rcChunk17 : List Nat := [2825, 451313, 530, 434049, 600625, 355, 302241, 617441, 418, 2521, 281185, 554881, 724417, 14133, 661073, 302241, 446833, 107681, 617441, 67, 402, 322, 275, 530, 1929, 360513, 11140, 281185, 554881, 724417, 703617, 595425, 114561, 67, 227, 338, 2025, 533297, 702673, 338, 11428, 2265, 703009, 616801, 338, 534257, 218737, 364561, 7125, 339649, 661457, 595425, 468129, 236097, 210, 419, 1257, 277361, 11236, 554881, 724417, 534257, 364561, 498, 308945, 225617, 496433, 467569, 339649, 239521, 744145, 195, 218, 425873, 7588, 384865, 703009, 488353, 616801, 194417, 111089, 67, 338, 534257, 595985, 218737, 364561, 232097, 419, 562, 339649, 723281, 20102, 538081, 183937, 121441, 67, 232097, 488353, 160]
def rcChunk18 : List Nat := [339649, 112, 10869, 267553, 277361, 434049, 467569, 600625, 744145, 498, 2985, 425873, 723281, 616241, 475585, 192, 17956, 308945, 418, 388993, 745857, 339, 274, 12054, 703009, 3669, 3957, 384865, 308945, 194417, 595985, 418, 338, 745857, 364561, 87, 553953, 2410, 554433, 90289, 83, 639841, 276977, 425601, 211361, 339649, 152945, 128, 226, 1481, 595425, 7684, 4932, 703009, 616801, 661457, 468129, 744145, 402, 546, 392641, 488353, 451313, 242993, 360513, 56, 93713, 83, 639841, 276977, 425601, 211361, 260449, 339649, 177041, 224, 418, 388993, 488353, 745265, 326337, 275, 3082, 661457, 745265, 468129, 236097, 488353, 528, 547, 392641, 163409, 371489, 400, 416, 448, 467, 3274, 2858, 326337]
def rcChunk19 : List Nat := [1578, 451313, 1018, 600625, 546, 3321, 201313, 97153, 83, 639841, 276977, 425601, 211361, 662497, 339649, 176, 488353, 112, 7317, 388993, 405137, 326337, 595425, 360513, 745857, 402, 2409, 318833, 723281, 616241, 367969, 192, 227, 468129, 450, 2697, 405601, 703009, 338, 563, 14500, 3370, 702673, 2986, 1258849, 947809, 97153, 118033, 8, 383905, 488353, 660401, 169665, 432, 615697, 336, 256, 240, 144, 64, 528, 80, 192, 112, 384, 160, 480, 560, 547, 371489, 178, 1065, 413489, 559233, 208, 402, 242993, 224, 322, 275, 3402, 468129, 323, 1482, 595985, 403, 1002, 538081, 475585, 17781, 413489, 298305, 559233, 210, 322, 451, 15382, 553953, 18244, 538081]
def rcChunk20 : List Nat := [475585, 371489, 451, 2714, 430465, 367969, 14229, 284945, 553953, 226, 468129, 236097, 307, 562, 19510, 425873, 723281, 14500, 641761, 367969, 242993, 562, 413489, 559233, 226, 355, 11942, 405601, 215233, 112, 17493, 513121, 533297, 298305, 724001, 210, 1257, 425873, 723281, 355, 641473, 302241, 418, 563, 20102, 639841, 276977, 425601, 211361, 537, 267553, 434049, 600625, 246481, 19493, 639841, 276977, 413489, 559233, 211361, 226, 355, 11942, 511873, 404753, 17716, 267553, 163409, 434049, 600625, 246481, 371489, 355, 2602, 512353, 277361, 467569, 18148, 538081, 267553, 121441, 434049, 600625, 307, 419, 15653, 16037, 10774, 554433, 90289, 19205, 639841, 513121, 276977, 425601, 211361, 724001, 226, 1481, 1003201]
def rcChunk21 : List Nat := [961729, 553953, 1064881, 836785, 405601, 511873, 480, 703009, 4900, 467569, 744145, 323, 547, 2794, 538081, 1449505, 475585, 121441, 434049, 600625, 232097, 226, 56, 534257, 364561, 15845, 511873, 641473, 404753, 112, 210, 194417, 595985, 111089, 218737, 232097, 419, 562, 339649, 326337, 302241, 20102, 425873, 723281, 302241, 418, 7588, 703009, 595985, 111089, 326337, 222177, 745857, 339121, 198001, 232097, 87, 1258849, 947809, 97153, 339121, 19109, 19397, 430465, 639841, 276977, 298305, 211361, 472289, 418, 2505, 1386625, 930433, 121441, 65985, 100641, 8, 255937, 339649, 532433, 432, 144, 512, 722721, 368, 480, 176, 128, 384, 112, 288, 160, 208, 496, 306, 93713, 745265, 531, 434049, 600625]
def rcChunk22 : List Nat := [354, 2137, 308945, 79793, 240, 275, 447505, 530, 3193, 554433, 90289, 352, 450, 704305, 304, 320, 339, 2058, 114561, 1450, 745265, 1114, 617441, 451, 2746, 595985, 111089, 416, 467, 76561, 472289, 66, 425, 326337, 745857, 1546, 661073, 553953, 446833, 107681, 969, 281185, 554881, 72865, 14133, 661073, 302241, 446833, 107681, 617441, 306, 451, 1833, 425873, 318833, 616241, 11044, 281185, 554881, 72865, 93713, 745265, 451, 704305, 338, 499, 2025, 662497, 97153, 367969, 14229, 284945, 553953, 446833, 704305, 107681, 563, 430465, 413489, 114, 681, 65985, 360513, 15077, 511873, 404753, 661073, 318385, 446833, 107681, 530, 11140, 11332, 281185, 554881, 156305, 19334, 384673, 702673, 14884]
def rcChunk23 : List Nat := [662497, 430465, 97153, 367969, 160049, 298305, 76561, 472289, 563, 3386, 183937, 329761, 475585, 121441, 288, 384, 304, 112, 17781, 298305, 559233, 702673, 86945, 208, 498, 275, 2985, 595985, 162, 467, 969, 425873, 616241, 339, 17956, 308945, 79793, 225617, 364561, 211, 794, 93713, 745265, 3957, 11477, 425873, 308945, 79793, 225617, 616241, 600625, 246481, 364561, 211, 71, 662497, 430465, 97153, 367969, 17781, 17829, 160049, 413489, 298305, 559233, 76561, 702673, 210, 338, 595985, 218737, 71, 281185, 72865, 239521, 3765, 3957, 517345, 554881, 425873, 308945, 93713, 225617, 616241, 745265, 275, 450, 704305, 447505, 55, 1131169, 986017, 1172097, 861057, 702673, 281185, 72865, 639841, 384, 554881]
def rcChunk24 : List Nat := [5380, 595425, 467, 3274, 662497, 1301377, 97153, 367969, 326337, 298305, 745857, 211361, 40, 1386625, 930433, 329761, 121441, 65985, 487809, 15077, 15461, 511873, 404753, 446833, 232097, 371489, 530, 3177, 512353, 916161, 812481, 615697, 383905, 488353, 660401, 18052, 18148, 329761, 475585, 121441, 288209, 600625, 419, 1546, 1258849, 947809, 97153, 367969, 409841, 916161, 812481, 722721, 662497, 383905, 488353, 430465, 480, 681601, 14596, 745857, 531, 2218, 1428097, 329761, 475585, 121441, 288209, 305601, 454785, 615697, 114, 40]
def refutCode00 : List Nat := rcChunk0 ++ rcChunk1 ++ rcChunk2 ++ rcChunk3 ++ rcChunk4 ++ rcChunk5 ++ rcChunk6 ++ rcChunk7 ++ rcChunk8 ++ rcChunk9 ++ rcChunk10 ++ rcChunk11 ++ rcChunk12 ++ rcChunk13 ++ rcChunk14 ++ rcChunk15 ++ rcChunk16 ++ rcChunk17 ++ rcChunk18 ++ rcChunk19 ++ rcChunk20 ++ rcChunk21 ++ rcChunk22 ++ rcChunk23 ++ rcChunk24

theorem refutCode00_valid : checkCode 60 initState00 refutCode00 = some [] := by
  decide

theorem initState00_valid : initState00.Valid := by
  intro i hi
  match i, hi with | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => decide

theorem no_zero_at_00 (S : Nat → Nat → Bool) (hS : OrthZ2Support S) (h00 : S 0 0 = false) : False := by
  have hm : initState00.Models S := by
    intro i hi j hj
    constructor
    · intro hb
      have h0 : i = 0 ∧ j = 0 := by
        have h : ∀ (a b : Fin 6), hasBit (initState00.k0.get a.val) b.val = true → a.val = 0 ∧ b.val = 0 := by decide
        exact h ⟨i, hi⟩ ⟨j, hj⟩ hb
      rw [h0.1, h0.2]; exact h00
    · intro hb
      have h : ∀ (a b : Fin 6), hasBit (initState00.k1.get a.val) b.val = false := by decide
      rw [h ⟨i, hi⟩ ⟨j, hj⟩] at hb; cases hb
  exact checkCode_sound 60 initState00 refutCode00 [] initState00_valid S hS hm refutCode00_valid

theorem bij6_lt (f : Nat → Nat) (hb : isBij6 f = true) (x : Nat) (hx : x < 6) : f x < 6 := by
  have h1 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h1 x (mem_all6 x hx))

theorem bij6_surj (f : Nat → Nat) (hb : isBij6 f = true) (y : Nat) (hy : y < 6) : ∃ x < 6, f x = y := by
  have h2 := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hb).1).2
  rcases List.any_eq_true.mp (List.all_eq_true.mp h2 y (mem_all6 y hy)) with ⟨x, hxm, hfx⟩
  have hxl : x < 6 := by
    have h : ∀ z ∈ all6, z < 6 := by decide
    exact h x hxm
  exact ⟨x, hxl, eq_of_beq hfx⟩

theorem bij6_inj (f : Nat → Nat) (hb : isBij6 f = true) (x1 x2 : Nat) (h1 : x1 < 6) (h2 : x2 < 6)
    (hfx : f x1 = f x2) : x1 = x2 := by
  have h3 := (Bool.and_eq_true _ _ |>.mp hb).2
  have hx := List.all_eq_true.mp (List.all_eq_true.mp h3 x1 (mem_all6 x1 h1)) x2 (mem_all6 x2 h2)
  have hbeq : (f x1 == f x2) = true := beq_iff_eq.mpr hfx
  rw [hbeq] at hx
  exact eq_of_beq (eq_of_beq hx).symm

theorem z2_sym_law_of_pred (S : Nat → Nat → Bool)
    (hpred : ∀ i1 i2 j1 j2, Z2_pred i1 i2 j1 j2 = true → (S i1 j1 && S i2 j2) = (S i1 j2 && S i2 j1)) :
    ∀ i1 i2 j1 j2, Z2_sym i1 i2 j1 j2 = true → (S i1 j1 && S i2 j2) = (S i1 j2 && S i2 j1) := by
  intro i1 i2 j1 j2 hsym
  simp only [Z2_sym, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hsym
  rcases hsym with ⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hj1⟩, hj2⟩, hni⟩, hnj⟩, hmod⟩
  by_cases hlt_i : i1 < i2
  · by_cases hlt_j : j1 < j2
    · exact hpred i1 i2 j1 j2 (by simp [Z2_pred, hlt_i, hi2, hlt_j, hj2, hmod])
    · have hgt_j : j2 < j1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt_j) hnj.symm
      exact (hpred i1 i2 j2 j1 (by simp [Z2_pred, hlt_i, hi2, hgt_j, hj1, hmod.symm])).symm
  · have hgt_i : i2 < i1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt_i) hni.symm
    by_cases hlt_j : j1 < j2
    · have h1 := hpred i2 i1 j1 j2 (by
        simp only [Z2_pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨⟨hgt_i, hi1⟩, hlt_j⟩, hj2⟩, ?_⟩
        rw [Nat.add_comm (S6_exp i2 j1), Nat.add_comm (S6_exp i2 j2)]; exact hmod.symm)
      rw [Bool.and_comm (S i2 j1), Bool.and_comm (S i2 j2)] at h1; exact h1.symm
    · have hgt_j : j2 < j1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt_j) hnj.symm
      have h1 := hpred i2 i1 j2 j1 (by
        simp only [Z2_pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨⟨hgt_i, hi1⟩, hgt_j⟩, hj1⟩, ?_⟩
        rw [Nat.add_comm (S6_exp i2 j2), Nat.add_comm (S6_exp i2 j1)]; exact hmod)
      rw [Bool.and_comm (S i2 j2), Bool.and_comm (S i2 j1)] at h1; exact h1

theorem orthZ2_pullback_gen (g : Bool) (S : Nat → Nat → Bool) (hS : OrthZ2Support S) :
    OrthZ2Support (fun i j => S (genL g i) (genR g j)) := by
  have hg : g ∈ ([false, true] : List Bool) := by cases g <;> decide
  have hall := List.all_eq_true.mp gens_valid g hg
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨hbijL, hbijR⟩, hz2eq⟩
  exact {
    row_nz := fun i hi => by
      rcases hS.row_nz (genL g i) (bij6_lt _ hbijL i hi) with ⟨y, hyl, hy⟩
      rcases bij6_surj _ hbijR y hyl with ⟨j, hjl, rfl⟩; exact ⟨j, hjl, hy⟩
    col_nz := fun j hj => by
      rcases hS.col_nz (genR g j) (bij6_lt _ hbijR j hj) with ⟨x, hxl, hx⟩
      rcases bij6_surj _ hbijL x hxl with ⟨i, hil, rfl⟩; exact ⟨i, hil, hx⟩
    row_ov_ne_one := fun r1 hr1 r2 hr2 c0 hc0 hr12 h1 h2 => by
      have hpne : genL g r1 ≠ genL g r2 := fun h => hr12 (bij6_inj _ hbijL r1 r2 hr1 hr2 h)
      rcases hS.row_ov_ne_one _ (bij6_lt _ hbijL r1 hr1) _ (bij6_lt _ hbijL r2 hr2) _ (bij6_lt _ hbijR c0 hc0) hpne h1 h2 with ⟨y, hyl, hyne, hy1, hy2⟩
      rcases bij6_surj _ hbijR y hyl with ⟨c', hc'l, rfl⟩
      exact ⟨c', hc'l, fun h => hyne (congrArg (genR g) h), hy1, hy2⟩
    col_ov_ne_one := fun c1 hc1 c2 hc2 r0 hr0 hc12 h1 h2 => by
      have hqne : genR g c1 ≠ genR g c2 := fun h => hc12 (bij6_inj _ hbijR c1 c2 hc1 hc2 h)
      rcases hS.col_ov_ne_one _ (bij6_lt _ hbijR c1 hc1) _ (bij6_lt _ hbijR c2 hc2) _ (bij6_lt _ hbijL r0 hr0) hqne h1 h2 with ⟨x, hxl, hxne, hx1, hx2⟩
      rcases bij6_surj _ hbijL x hxl with ⟨r', hr'l, rfl⟩
      exact ⟨r', hr'l, fun h => hxne (congrArg (genL g) h), hx1, hx2⟩
    z2_law := fun i1 i2 j1 j2 hpred => by
      have hlt : i1 < i2 ∧ i2 < 6 ∧ j1 < j2 ∧ j2 < 6 := by
        simp only [Z2_pred, Bool.and_eq_true, decide_eq_true_eq] at hpred
        exact ⟨hpred.1.1.1.1, hpred.1.1.1.2, hpred.1.1.2, hpred.1.2⟩
      have heq := List.all_eq_true.mp (List.all_eq_true.mp hz2eq (i1, i2) (mem_allPairs6 i1 i2 hlt.1 hlt.2.1)) (j1, j2) (mem_allPairs6 j1 j2 hlt.2.2.1 hlt.2.2.2)
      have hsym' : Z2_sym (genL g i1) (genL g i2) (genR g j1) (genR g j2) = true := (eq_of_beq heq).trans hpred
      exact z2_sym_law_of_pred S hS.z2_law _ _ _ _ hsym'
  }

theorem orthZ2_pullback_word (w : List Bool) : ∀ S, OrthZ2Support S →
    OrthZ2Support (fun i j => S (applyWord genL w i) (applyWord genR w j)) := by
  induction w with
  | nil => intro S hS; exact hS
  | cons g gs ih =>
    intro S hS
    exact ih (fun i j => S (genL g i) (genR g j)) (orthZ2_pullback_gen g S hS)

/-- MAIN SUPPORT RIGIDITY THEOREM (0 sorry, 0 native_decide, standard core axioms only):
    Every 6x6 Boolean matrix satisfying row/col nonzeroness, no single-overlap orthogonality,
    and the 45 duad-syntheme Z2(S_6) support equations MUST have full support. -/
theorem orth_support_must_be_full (S : Nat → Nat → Bool) (hS : OrthZ2Support S) :
    ∀ r < 6, ∀ c < 6, S r c = true := by
  intro r hr c hc
  cases hrc : S r c with
  | true => rfl
  | false =>
    exfalso
    have hhit := List.all_eq_true.mp (List.all_eq_true.mp rcWord_hits r (mem_all6 r hr)) c (mem_all6 c hc)
    simp only [Bool.and_eq_true, beq_iff_eq] at hhit
    have hS' := orthZ2_pullback_word (rcWord r c) S hS
    have h00' : S (applyWord genL (rcWord r c) 0) (applyWord genR (rcWord r c) 0) = false := by
      rw [hhit.1, hhit.2]; exact hrc
    exact no_zero_at_00 _ hS' h00'

end MarcusOliveira
