import VerifiedTalmud.Catalog
/-! 60a:2. The first flag marks the view that placing needs an olive-bulk, as giving does. The question is left unresolved. -/
namespace Talmud.DropOfOilOnAMealOffering
open Catalog

def words : List String := ["ואיכא", "דאמרי", "אמר", "רב", "יצחק", "בר", "יוסף", "בעי", "רבי", "יוחנן", "נתן", "משהו", "שמן", "על", "גבי", "כזית", "מנחה", "מהו", "מי", "בעינן", "שימה", "כנתינה", "או", "לא", "תיקו"]

abbrev disqualifies (placingNeedsOliveBulk oliveBulkOil : Bool) := !placingNeedsOliveBulk || oliveBulkOil

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 3).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["נתן", "משהו", "שמן", "על", "גבי", "כזית", "מנחה", "מהו"]) ∧
    (disqualifies n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 7 = ["מי", "בעינן", "שימה", "כנתינה", "או", "לא", "תיקו"]) ∧
    (disqualifies n false = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DropOfOilOnAMealOffering
