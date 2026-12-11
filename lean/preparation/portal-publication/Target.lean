import Mathlib

/-- Setting of note.tex §1: `X` is closed under conjugation by `H = ⟨X⟩`. -/
def wpConjClosed {G : Type} [Group G] (X : Set G) : Prop :=
  ∀ h ∈ Subgroup.closure X, ∀ x ∈ X, h * x * h⁻¹ ∈ X

/-- The `H`-conjugation orbit of `x` inside `X`. -/
def wpOrb {G : Type} [Group G] (X : Set G) (x : G) : Set G :=
  {y | y ∈ X ∧ ∃ h ∈ Subgroup.closure X, y = h * x * h⁻¹}

/-- Corollary 3 (note.tex `cor:inverseclosure`): a conjugation subquandle is
inverse-closed iff inversion maps each conjugation orbit onto a conjugation
orbit; and inverse-closure does not force every `x ∈ X` to be `H`-conjugate
to `x⁻¹` (correcting the orbitwise assertion of Ta's Remark 2.14). -/
def wishpool_target_prop : Prop :=
  (∀ (G : Type) [Group G] [Finite G] (X : Set G),
      X.Nonempty → wpConjClosed X →
        ((∀ x ∈ X, x⁻¹ ∈ X) ↔
          ∀ x ∈ X, ∃ y ∈ X, (fun g => g⁻¹) '' wpOrb X x = wpOrb X y)) ∧
  ¬ (∀ (G : Type) [Group G] [Finite G] (X : Set G),
      X.Nonempty → wpConjClosed X → (∀ x ∈ X, x⁻¹ ∈ X) →
        ∀ x ∈ X, ∃ h ∈ Subgroup.closure X, x⁻¹ = h * x * h⁻¹)
