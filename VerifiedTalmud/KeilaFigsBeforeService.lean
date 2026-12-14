import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:13. The first flag says what he consumed intoxicates, the second that he entered the Temple and served. The baraita follows Rabbi Yehuda, for whom these intoxicate. Rav Yehuda bar Aḥotai then rules like Rabbi Eliezer, and Rav praises Rabbi Elazar; which Eliezer or Elazar is meant is not settled, so neither is named. Flogging requires both an intoxicating food and service in the Temple. -/
namespace Talmud.KeilaFigsBeforeService
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתניא", "אכל", "דבילה", "קעילית", "ושתה", "דבש", "או", "חלב", "ונכנס", "למקדש", "ושימש", "לוקה", "כמאן", "כר'", "יהודה", "אמר", "רב", "יהודה", "בר", "אחותאי", "הלכה", "כרבי", "אליעזר", "וקרי", "רב", "עליה", "דרבי", "אלעזר", "טובינא", "דחכימי"]

abbrev flogged (intoxicating served : Bool) : Bool := intoxicating && served

def inPassage (p : Person) : Bool :=
  if p = «rav-yehuda-b-ahotai» then decide ((words.drop 20).take 3 = ["יהודה", "בר", "אחותאי"]) else
  if p = «rav» then decide ((words.drop 26).take 2 = ["וקרי", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehuda-b-ahotai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 11 = ["אכל", "דבילה", "קעילית", "ושתה", "דבש", "או", "חלב", "ונכנס", "למקדש", "ושימש", "לוקה"]) ∧
    (flogged true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehuda-b-ahotai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["ונכנס", "למקדש", "ושימש", "לוקה"]) ∧
    (flogged a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KeilaFigsBeforeService
