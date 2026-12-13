import VerifiedTalmud.Catalog

namespace Talmud.PenEntrance
open Catalog
set_option autoImplicit false

/- Whole cubits measured separately from the threshold in either direction. -/
def threshold (p : Person) (inside outside : Nat) :=
  (p = «rabbi-akiva» ∨ p = «rabbi-yehoshua-b-hananyah») ∧ inside ≤ 2 ∧ outside ≤ 2

theorem full_span (a b : Nat) (h : threshold «rabbi-akiva» a b) :
    a+b ≤ 4 ∧ (a+b = 4 ↔ a = b ∧ b = 2) := by
  unfold threshold at h
  omega

theorem redistribution (k : Nat) (h : 0 < k) :
    ¬threshold «rabbi-yehoshua-b-hananyah» (2+k) (2-k) := by
  unfold threshold
  omega

theorem comparison (depth : Nat) :
    (∀ i, i ≤ depth → threshold «rabbi-akiva» i 0) ↔ depth ≤ 2 := by
  constructor
  · exact fun h => (h depth (Nat.le_refl _)).2.1
  · exact fun h i hi => ⟨.inl rfl,by omega,by decide⟩

end Talmud.PenEntrance
