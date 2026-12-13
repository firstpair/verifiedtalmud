import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 105a:5. Amram reports Rav's distinction between Kiddush and Havdalah. The following qualifications distinguish starting from continuing and water from wine or beer.
MODEL: only an ordinary meal and the listed beverages, before the relevant blessing. Compare water policies separately.
-/
namespace Talmud.TransitionMeal
open Catalog

def meal (reporter teacher : Person) (entry begun : Prop) :=
  reporter = «rav-amram» ∧ teacher = «rav» ∧ ¬entry ∧ begun

theorem asymmetry (started : Prop) :
    (meal «rav-amram» «rav» False started ∧
      ¬meal «rav-amram» «rav» True started) ↔ started := by
  simp [meal]

theorem noUniformPolicy :
    ¬ ∃ f : Prop → Prop, ∀ start entry, meal «rav-amram» «rav» entry start ↔ f entry := by
  rintro ⟨f,h⟩
  have a := h False False
  have b := h True False
  simp [meal] at a b
  grind

def drink (school : Person) (water : Prop) := school = «rav-ashi» ∧ water

theorem beverage (w : Prop) :
    (drink «rav-ashi» w ∧ ¬drink «rav-huna» w) ↔ w := by
  simp [drink,«rav-ashi»,«rav-huna»]

end Talmud.TransitionMeal
