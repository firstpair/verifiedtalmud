import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63a:14. Rabbi Hiyya replies to Rav’s objection with two jointly sufficient grounds for appreciation.
MODEL: Model the counterfactual rule that distress excludes gratitude alongside Hiyya’s sufficiency claim, without attributing that rule to Rav as doctrine.
-/
namespace Talmud.HouseholdGratitudeReply
open Catalog

def test (v : Person) (d c p g : Prop) := v=«rabbi-chiyya» ∧ (c ∧ p → g) ∨ v=«rav» ∧ (d → ¬g)

theorem criterion (d c p : Prop) :
    (∃ g, test «rabbi-chiyya» d c p g ∧ test «rav» d c p g) ↔ ¬(d ∧ c ∧ p) := by
  simp [test,«rabbi-chiyya»,«rav»]
  constructor
  · grind
  · intro t
    exact ⟨c ∧ p, by grind⟩

theorem boundary (d c p : Prop) :
    (∀ g, test «rabbi-chiyya» d c p g ∧ test «rav» d c p g) ↔ ¬d ∧ ¬(c ∧ p) := by
  constructor
  · intro h
    have u := h False
    have t := h True
    simp [test,«rabbi-chiyya»,«rav»] at u t <;> grind
  · simp [test,«rabbi-chiyya»,«rav»] <;> grind

end Talmud.HouseholdGratitudeReply
