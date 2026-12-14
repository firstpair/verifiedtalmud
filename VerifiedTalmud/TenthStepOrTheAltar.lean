import VerifiedTalmud.Catalog
/-! 54a:3–5. The first flag marks blowing on the tenth step, the second on the altar. Whoever counts one place does not count the other, so no one has both. Rabbi Eliezer ben Yaakov is left unnamed: the catalog’s two entries for him have identical references. Places: 10 the tenth step (the Rabbis), 0 on the altar (Rabbi Eliezer ben Yaakov, for whom the step is not a gate). -/
namespace Talmud.TenthStepOrTheAltar
open Catalog

def paragraph3 : List String := ["ע\"ש", "שבתוך", "החג", "כו':", "ואילו", "למעלה", "עשירית", "לא", "קתני", "מתניתין", "מני", "רבי", "אליעזר", "בן", "יעקב", "היא", "דתניא", "שלש", "למעלה", "עשירית", "ר'", "אליעזר", "בן", "יעקב", "אומר", "שלש", "על", "גבי", "המזבח"]
def paragraph4 : List String := ["האומר", "למעלה", "עשירית", "אינו", "אומר", "ע\"ג", "המזבח", "והאומר", "ע\"ג", "המזבח", "אינו", "אומר", "למעלה", "עשירית"]
def paragraph5 : List String := ["מ\"ט", "דר'", "אליעזר", "בן", "יעקב", "כיון", "דתקע", "לפתיחת", "שערים", "למעלה", "עשירית", "למה", "לי", "דתקע", "האי", "לאו", "שער", "הוא", "הלכך", "ע\"ג", "המזבח", "עדיף", "ורבנן", "סברי", "כיון", "דתקע", "למילוי", "המים", "ע\"ג", "המזבח", "למה", "לי", "הלכך", "למעלה", "העשירית", "עדיף"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev compatible (tenthStep altar : Bool) : Bool := !(tenthStep && altar)
abbrev placeOf (rabbis : Bool) : Nat := if rabbis then 10 else 0

theorem textualCase (t a : Bool) :
    ((words.drop 29).take 7 = ["האומר", "למעלה", "עשירית", "אינו", "אומר", "ע\"ג", "המזבח"]) ∧
    (compatible t a = true ↔ (t = false ∨ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence  :
    ((words.drop 61).take 4 = ["הלכך", "ע\"ג", "המזבח", "עדיף"] ∧
     (words.drop 75).take 4 = ["הלכך", "למעלה", "העשירית", "עדיף"]) ∧
    (placeOf true = 10 ∧ placeOf false = 0 ∧ compatible true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenthStepOrTheAltar
