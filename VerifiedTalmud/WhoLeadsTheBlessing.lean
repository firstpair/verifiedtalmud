import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 47a:13–14. The first flag selects the rule that the greatest person leads. With it off, only presence at the main part of the meal counts. The flag records that he could renounce his property and become poor, the reason the Gemara gives. -/
namespace Talmud.WhoLeadsTheBlessing
open Catalog

def paragraph13 : List String := ["תלמידי", "דרב", "הוו", "יתבי", "בסעודתא", "על", "רב", "אחא", "אמרי", "אתא", "גברא", "רבא", "דמברך", "לן", "אמר", "להו", "מי", "סבריתו", "דגדול", "מברך", "עיקר", "שבסעודה", "מברך", "והלכתא", "גדול", "מברך", "אע\"ג", "דאתא", "לבסוף:"]
def paragraph14 : List String := ["אכל", "דמאי", "וכו':", "הא", "לא", "חזי", "ליה", "כיון", "דאי", "בעי", "מפקר", "להו", "לנכסיה", "והוי", "עני", "וחזי", "ליה", "דתנן", "מאכילין", "את", "העניים", "דמאי", "ואת", "האכסניא", "דמאי", "ואמר", "רב", "הונא", "תנא", "ב\"ש", "אומרים", "אין", "מאכילין", "את", "העניים", "ואת", "האכסניא", "דמאי:"]

def words : List String := paragraph13 ++ paragraph14
abbrev blesses (greatRule isGreat isMain : Bool) := if greatRule then isGreat else isMain
abbrev fit (canRenounce : Bool) := canRenounce

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["תלמידי", "דרב"]) else
  if p = «rav-huna» then decide ((words.drop 54).take 3 = ["ואמר", "רב", "הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((paragraph13.drop 6).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (g m : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 3 = ["עיקר", "שבסעודה", "מברך"]) ∧
    (blesses false g m = m)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

theorem consequence (c : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 47).take 7 = ["מאכילין", "את", "העניים", "דמאי", "ואת", "האכסניא", "דמאי"]) ∧
    (fit c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhoLeadsTheBlessing
