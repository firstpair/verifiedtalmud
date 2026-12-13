import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:1:3. Rav limits the plank concession to pilgrims. Another report reads the pilgrimage as a time restriction.
MODEL: Compare the two necessary conditions in isolation, without choosing among the other interpretations.
-/
namespace Talmud.PilgrimageWellScope
open Catalog

def test (v : Person) (pilgrim season timeOnly : Prop) := v=«rav» ∧ (timeOnly ∧ season ∨ ¬timeOnly ∧ pilgrim)

theorem criterion (p s : Prop) :
    (test «rav» p s False ↔ test «rav» p s True) ↔ (p ↔ s) := by
  simp [test] at * <;> grind

theorem boundary (p s : Prop) :
    (∀ t : Prop, test «rav» p s t) ↔ p ∧ s := by
  constructor
  · intro h
    exact ⟨by simpa [test] using h False,by simpa [test] using h True⟩
  · intro h t
    simp [test,h.1,h.2] <;> grind

end Talmud.PilgrimageWellScope
