/-
  E8TwinPrimeIVM.lean
  E8 Lattice Singularity — Twin Prime & E8/IVM Hexagonal Doublet Model
  Standalone pure core Lean 4 (v4.37.1) verification module (15 theorems).
  Zero Mathlib dependencies, zero `sorry`, zero `native_decide`, zero custom axioms.
  Verify locally with:  lean E8TwinPrimeIVM.lean

  Epistemic Scope:
  - Tier 1: Unconditional 6k ± 1 modular theorem, flagship E8/IVM twin prime
    witnesses (including (239, 241) straddling 240), and E8/IVM invariants.
  - Tier 2: Conditional v20 BRST persistence theorem for twin prime doublets.
  - Tier 3: Explicitly NOT an unconditional ZFC proof of the Twin Prime Conjecture.
-/

namespace E8TwinPrimeIVM

/-! ### 1. Tier 1 — Unconditional 6k ± 1 Modular Structure -/

/-- Any twin prime pair (p, p + 2) with p > 3 has midpoint (p + 1) divisible by 6. -/
theorem twin_prime_midpoint_mod6 (p : Nat)
    (hOdd : p % 2 = 1) (hNot3a : p % 3 ≠ 0) (hNot3b : (p + 2) % 3 ≠ 0) :
    (p + 1) % 6 = 0 := by
  have h2 : (p + 1) % 2 = 0 := by clear hNot3a hNot3b; omega
  have h3 : (p + 1) % 3 = 0 := by clear hOdd h2; omega
  obtain ⟨k, hk⟩ : ∃ k, p + 1 = 3 * k := ⟨(p + 1) / 3, by clear hOdd hNot3a hNot3b h2; omega⟩
  clear hOdd hNot3a hNot3b h3
  rw [hk] at h2 ⊢
  have hk2 : k % 2 = 0 := by clear hk; omega
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by clear hk h2; omega⟩
  subst hm
  clear hk h2 hk2
  omega

/-- Symmetric doublet sum around a 6k hexagonal Vector Equilibrium node. -/
theorem hexagonal_doublet_sum (k : Nat) (hk : k ≥ 1) :
    (6 * k - 1) + (6 * k + 1) = 12 * k := by
  omega

/-! ### 2. Tier 1 — Pure-Core Decidable Primality & Flagship Witnesses -/

def hasNoDivisorFrom (n k fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if k * k > n then true
    else if n % k == 0 then false
    else hasNoDivisorFrom n (k + 1) fuel'

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else hasNoDivisorFrom n 2 n

def isTwinPrime (p : Nat) : Bool :=
  isPrimeBool p && isPrimeBool (p + 2)

theorem twin_3_5 : isTwinPrime 3 = true := by decide
theorem twin_5_7 : isTwinPrime 5 = true := by decide
theorem twin_29_31 : isTwinPrime 29 = true := by decide
theorem twin_59_61 : isTwinPrime 59 = true := by decide
theorem twin_137_139 : isTwinPrime 137 = true := by decide
theorem twin_239_241 : isTwinPrime 239 = true := by decide
theorem twin_281_283 : isTwinPrime 281 = true := by decide

/-! ### 3. Tier 1 — E8 x IVM Structural & Viazovska Packing Invariants -/

def e8Roots : Nat := 240
def ivmPos : Nat := 32
def ivmNeg : Nat := 32

theorem e8_roots_is_6_times_40 : e8Roots = 6 * 40 := rfl

theorem e8_roots_straddled_by_twins :
    isTwinPrime (e8Roots - 1) = true := by decide

theorem ivm_chiral_parity : ivmPos + ivmNeg = 64 := rfl

theorem kappa_7_5_modulo_lock : e8Roots % (ivmPos * 15 / 2) = 0 := rfl

/-- Viazovska's 8D sphere-packing density Delta_E8 = pi^4 / 384.
    Using 3.14159 < pi < 3.14160, prove 0.2536 < Delta_E8 < 0.2537. -/
theorem viazovska_packing_bracket :
    2536 * 384 * 10 ^ 16 < 314159 ^ 4 ∧ 314160 ^ 4 < 2537 * 384 * 10 ^ 16 := by
  decide

/-! ### 4. Tier 2 — Conditional v20 BRST Persistence Theorem -/

/-- Conditional v20.md Axiom: BRST-admissible zero-entropy persistence of the
    E8 x IVM projection requires minimal-gap twin prime doublets above every scale N. -/
def V20BRSTTwinPersistence : Prop :=
  ∀ N : Nat, ∃ p : Nat, p ≥ N ∧ isTwinPrime p = true

/-- Conditional Theorem (Tier 2): Under the v20 BRST persistence axiom, twin primes
    do not terminate at any finite bound N. -/
theorem conditional_v20_infinitely_many_twins
    (hPersist : V20BRSTTwinPersistence) :
    ∀ N : Nat, ∃ p : Nat, p ≥ N ∧ isTwinPrime p = true :=
  hPersist

/-! ### 5. Compile-Time Axiom Audit (All 15 Theorems) -/
#print axioms twin_prime_midpoint_mod6
#print axioms hexagonal_doublet_sum
#print axioms twin_3_5
#print axioms twin_5_7
#print axioms twin_29_31
#print axioms twin_59_61
#print axioms twin_137_139
#print axioms twin_239_241
#print axioms twin_281_283
#print axioms e8_roots_is_6_times_40
#print axioms e8_roots_straddled_by_twins
#print axioms ivm_chiral_parity
#print axioms kappa_7_5_modulo_lock
#print axioms viazovska_packing_bracket
#print axioms conditional_v20_infinitely_many_twins

end E8TwinPrimeIVM
