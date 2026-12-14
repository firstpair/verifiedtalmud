import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47a:9. The flags are payment, pulling the goods, and whether the case is a common one. The Sages’ decree requiring pulling covers only common cases. A true flag marks a coin offered as the object of exchange. -/
namespace Talmud.CoinsAndCommonCases
open Catalog

def words : List String := ["לא", "רב", "הונא", "סבר", "לה", "כרבי", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "ומפני", "מה", "אמרו", "משיכה", "קונה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חטיך", "בעלייה", "מלתא", "דשכיחא", "גזרו", "בה", "רבנן", "ומלתא", "דלא", "שכיחא", "לא", "גזרו", "בה", "רבנן", "אמר", "ליה", "מר", "הונא", "בריה", "דרב", "נחמן", "לרב", "אשי", "אתון", "הכי", "מתניתו", "לה", "אנן", "הכי", "מתנינן", "לה", "וכן", "אמר", "רב", "הונא", "אין", "מטבע", "נעשה", "חליפין"]

abbrev acquires (moneyPaid pulled common : Bool) := pulled || (moneyPaid && !common)
abbrev exchangeValid (coin : Bool) := !coin

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-nahman» then decide ((words.drop 39).take 4 = ["הונא", "בריה", "דרב", "נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 44).take 1 = ["אשי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-huna» then decide ((words.drop 53).take 4 = ["וכן", "אמר", "רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna-b-rav-nahman» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 24).take 5 = ["מלתא", "דשכיחא", "גזרו", "בה", "רבנן"]) ∧
    (acquires true false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-huna-b-rav-nahman» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 57).take 4 = ["אין", "מטבע", "נעשה", "חליפין"]) ∧
    (exchangeValid k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.CoinsAndCommonCases
