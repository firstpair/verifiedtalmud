import VerifiedTalmud.Catalog
/-! 12a:10–11. The first flag marks one of those days and the second that the animals came on their own. Day 0 is Shabbat, as a favor; day 1 a Festival, for food; day 2 the intermediate days, for wages. The ranking is the modeling assumption. -/
namespace Talmud.FavorFoodAndWagesOnFestivals
open Catalog

def paragraph10 : List String := ["ת\"ר", "אין", "מדיירין", "לא", "בשבתות", "ולא", "בימים", "טובים", "ולא", "בחולו", "של", "מועד", "ואם", "באו", "מאליהן", "מותר"]
def paragraph11 : List String := ["ואין", "מסייעין", "אותן", "ואין", "מוסרין", "להם", "שומר", "לנער", "את", "צאנם", "היה", "שכיר", "שבת", "שכיר", "חדש", "שכיר", "שנה", "שכיר", "שבוע", "מסייעין", "אותן", "ומוסרין", "להם", "שומר", "לנער", "את", "צאנם", "ר'", "אומר", "בשבת", "בטובה", "ביו\"ט", "במזונות", "במועד", "בשכר", "אמר", "רב", "יוסף", "הלכתא", "כרבי:"]

def words : List String := paragraph10 ++ paragraph11
abbrev allowed (holyDay cameAlone : Bool) := !holyDay || cameAlone
abbrev compensation (day : Nat) : Nat := if day = 0 then 0 else if day = 1 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 53).take 3 = ["יוסף", "הלכתא", "כרבי:"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 51).take 4 = ["אמר", "רב", "יוסף", "הלכתא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 4 = ["ואם", "באו", "מאליהן", "מותר"]) ∧
    (allowed true c = c ∧ allowed false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 45).take 6 = ["בשבת", "בטובה", "ביו\"ט", "במזונות", "במועד", "בשכר"]) ∧
    (compensation 0 < compensation 1 ∧ compensation 1 < compensation 2 ∧ compensation 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FavorFoodAndWagesOnFestivals
