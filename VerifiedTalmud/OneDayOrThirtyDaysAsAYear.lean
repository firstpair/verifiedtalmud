import VerifiedTalmud.Catalog
/-! 10b:6–8. Rabbi Yoḥanan says both Tannaim expound the same verse. For Rabbi Meir one day of a year counts as a year. ר"מ is Rabbi Meir. The other Tanna (written ר"א, left unnamed) learns from “on the first day of the month” that a day counts as a month, so thirty days count as a year. -/
namespace Talmud.OneDayOrThirtyDaysAsAYear
open Catalog

def paragraph6 : List String := ["א\"ר", "יוחנן", "ושניהן", "מקרא", "אחד", "דרשו", "(בראשית", "ח,", "יג)", "ויהי", "באחת", "ושש", "מאות", "שנה", "בראשון", "באחד", "לחדש", "ר\"מ", "סבר", "מדאכתי", "יום", "אחד", "הוא", "דעייל", "בשנה", "וקא", "קרי", "לה", "שנה", "שמע", "מינה", "יום", "אחד", "בשנה", "חשוב", "שנה"]
def paragraph7 : List String := ["ואידך", "אי", "כתיב", "בשש", "מאות", "ואחת", "שנה", "כדקאמרת", "השתא", "דכתיב", "באחת", "ושש", "מאות", "שנה", "שנה", "אשש", "מאות", "קאי", "ומאי", "אחת", "אתחלתא", "דאחת", "קאמר"]
def paragraph8 : List String := ["ור\"א", "מ\"ט", "דכתיב", "בראשון", "באחד", "לחדש", "מדאכתי", "יום", "אחד", "הוא", "דעייל", "בחדש", "וקא", "קרי", "ליה", "חדש", "ש\"מ", "יום", "אחד", "בחדש", "חשוב", "חדש", "ומדיום", "אחד", "בחדש", "חשוב", "חדש", "ל'", "יום", "בשנה", "חשובין", "שנה", "וחדש", "למנוייו", "ושנה", "למנוייה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev countsAsYear (meirView : Bool) (days : Nat) : Bool := if meirView then decide (1 ≤ days) else decide (30 ≤ days)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 12 = ["ר\"מ", "סבר", "מדאכתי", "יום", "אחד", "הוא", "דעייל", "בשנה", "וקא", "קרי", "לה", "שנה"]) ∧
    (countsAsYear true 1 = true ∧ countsAsYear true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 86).take 5 = ["ל'", "יום", "בשנה", "חשובין", "שנה"]) ∧
    (countsAsYear false 30 = true ∧ countsAsYear false 29 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDayOrThirtyDaysAsAYear
