import VerifiedTalmud.Catalog
/-! 101a:6–7. The second flag marks offerings of that occasion only. Rava assigns both teachings to Rabbi Neḥemya and separates them by this distinction. The question of how each side reads the verses follows. The model restricts only the acute mourner. -/
namespace Talmud.OfferingsOfTheHourInMourning
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "אידי", "ואידי", "רבי", "נחמיה", "ולא", "קשיא", "כאן", "בקדשי", "שעה", "כאן", "בקדשי", "דורות"]
def paragraph7 : List String := ["רבי", "נחמיה", "היכי", "מתריץ", "להני", "קראי", "ורבנן", "היכי", "מתרצי", "להו", "להני", "קראי"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayEat (acuteMourner ofTheHour : Bool) := !acuteMourner || ofTheHour

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 4).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 8).take 6 = ["כאן", "בקדשי", "שעה", "כאן", "בקדשי", "דורות"]) ∧
    (mayEat true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 14).take 6 = ["רבי", "נחמיה", "היכי", "מתריץ", "להני", "קראי"]) ∧
    (mayEat false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OfferingsOfTheHourInMourning
