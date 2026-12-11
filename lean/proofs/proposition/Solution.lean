import Target

private theorem inv_conjugate {G : Type} [Group G] (h x : G) :
    (h * x * h⁻¹)⁻¹ = h * x⁻¹ * h⁻¹ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc]

private theorem image_inverse_orbit {G : Type} [Group G] {X : Set G}
    (hX : wpConjClosed X) (hInv : ∀ x ∈ X, x⁻¹ ∈ X) {x : G} (hx : x ∈ X) :
    (fun g => g⁻¹) '' wpOrb X x = wpOrb X x⁻¹ := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, h, hh, rfl⟩, rfl⟩
    exact ⟨hInv _ hw, h, hh, inv_conjugate h x⟩
  · rintro ⟨_, h, hh, rfl⟩
    refine ⟨h * x * h⁻¹, ⟨hX h hh x hx, h, hh, rfl⟩, ?_⟩
    exact inv_conjugate h x

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro G _ _ X _ hX
    constructor
    · intro hInv x hx
      exact ⟨x⁻¹, hInv x hx, image_inverse_orbit hX hInv hx⟩
    · intro hOrbits x hx
      obtain ⟨y, _, hy⟩ := hOrbits x hx
      have hxOrb : x ∈ wpOrb X x := ⟨hx, 1, one_mem _, by simp⟩
      have hxInv : x⁻¹ ∈ wpOrb X y := hy ▸ ⟨x, hxOrb, rfl⟩
      exact hxInv.1
  · intro hAll
    let G := Multiplicative (ZMod 3)
    let x : G := Multiplicative.ofAdd (1 : ZMod 3)
    have hne : (Set.univ : Set G).Nonempty := ⟨x, Set.mem_univ x⟩
    have hX : wpConjClosed (Set.univ : Set G) :=
      fun h _ y _ => Set.mem_univ (h * y * h⁻¹)
    obtain ⟨h, _, heq⟩ := hAll G Set.univ hne hX
      (fun y _ => Set.mem_univ y⁻¹) x (Set.mem_univ x)
    have hconj : h * x * h⁻¹ = x := by rw [mul_comm h x, mul_assoc, mul_inv_cancel, mul_one]
    have hinv : x⁻¹ = x := heq.trans hconj
    have hz : -(1 : ZMod 3) = 1 := congrArg Multiplicative.toAdd hinv
    exact (by decide : (-1 : ZMod 3) ≠ 1) hz
