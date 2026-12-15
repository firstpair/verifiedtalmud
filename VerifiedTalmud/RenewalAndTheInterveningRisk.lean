import VerifiedTalmud.Catalog
/-! 55a:10. Model Rabbi Meir’s permissive result with renewal and no fatal intervening event. The other ruling includes the intervening risk as decisive. Use the final cited classification of human skin as flesh together with the retained renewal premise. -/
namespace Talmud.RenewalAndTheInterveningRisk
open Catalog

def words : List String := ["והרי", "עור", "דגזעו", "מחליף", "ותנן", "הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים", "פוסלין", "ואפילו", "רבנן", "לא", "קפסלי", "אלא", "דאדהכי", "והכי", "שליט", "בה", "אוירא", "ומתה", "ולעולם", "גזעו", "מחליף", "ותנינן", "אלו", "שעורותיהם", "כבשרן", "עור", "האדם"]

abbrev fit (renews intervening : Bool) := renews && !intervening

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["והרי", "עור", "דגזעו", "מחליף"] ∧
     (words.drop 5).take 6 = ["הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים", "פוסלין"]) ∧
    (fit r false ≠ fit r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 11 = ["ואפילו", "רבנן", "לא", "קפסלי", "אלא", "דאדהכי", "והכי", "שליט", "בה", "אוירא", "ומתה"] ∧
     (words.drop 22).take 3 = ["ולעולם", "גזעו", "מחליף"] ∧
     (words.drop 26).take 5 = ["אלו", "שעורותיהם", "כבשרן", "עור", "האדם"]) ∧
    (fit true true = false ∧ words.reverse.take 2 = ["האדם","עור"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenewalAndTheInterveningRisk
