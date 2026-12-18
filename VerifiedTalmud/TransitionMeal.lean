import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 105a:5. Amram reports Rav's distinction between Kiddush and Havdalah. The following qualifications distinguish starting from continuing and water from wine or beer.
MODEL: only an ordinary meal and the listed beverages, before the relevant blessing. Compare water policies separately.
-/
namespace Talmud.TransitionMeal
open Catalog

def meal (reporter teacher : Person) (entry begun : Prop) :=
  reporter = «rav-amram» ∧ teacher = «rav» ∧ ¬entry ∧ begun

def attribution7 : List String := ["ופליגא", "דרב", "הונא", "דרב", "הונא", "חזייה", "לההוא", "גברא", "דשתה", "מיא", "קודם", "הבדלה", "אמר", "ליה", "לא", "מיסתפי", "מר", "מאסכרה", "דתנא", "משמיה", "דרבי", "עקיבא", "כל", "הטועם", "כלום", "קודם", "שיבדיל", "מיתתו", "באסכרה", "רבנן", "דבי", "רב", "אשי", "לא", "קפדי", "אמיא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution7.drop 20).take 2 = ["דרבי", "עקיבא"]) else
  false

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
    (participant «rabbi-akiva» = true) ∧
    ((drink «rav-ashi» w ∧ ¬drink «rav-huna» w) ↔ w) := by
  refine ⟨by decide, ?_⟩
  simp [drink,«rav-ashi»,«rav-huna»]

end Talmud.TransitionMeal
