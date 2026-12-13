import VerifiedTalmud.Catalog

namespace Talmud.AdjacentFestivals
open Catalog
set_option autoImplicit false

/-! DISPUTE 4a:12–15. MODELING two candidate barriers to using
an egg on the next holy day, excluding independent restrictions. -/
def blocked (same prep : Prop) := same ∨ prep
def fits (p : Person) (same prep : Prop) :=
  (p = «rav» ∧ blocked same prep) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ ¬blocked same prep)

theorem disagreement (same a b : Prop) :
    (fits «rav» same a ∧ fits «rabbi-yochanan-b-napacha» same b) ↔
      ¬same ∧ a ∧ ¬b := by
  have : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fits blocked
  grind

theorem rav_alone (s : Prop) :
    (∃ p, fits «rav» s p) ∧ (fits «rav» s False ↔ s) := by
  exact ⟨⟨True,Or.inl ⟨rfl,Or.inr trivial⟩⟩, by
    simp [fits,blocked,show «rav» ≠ «rabbi-yochanan-b-napacha» by decide]⟩

theorem preparation_required (s p : Prop) (h : ¬s) :
    fits «rav» s p ↔ p := by
  simp [fits,blocked,h,show «rav» ≠ «rabbi-yochanan-b-napacha» by decide]

end Talmud.AdjacentFestivals
