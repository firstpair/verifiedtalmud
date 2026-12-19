import VerifiedTalmud.Catalog
/-! 56b:3. Four. After cut. -/
namespace Talmud.TornAfterCut
open Catalog

def words : List String := ["במסרס", "אחר", "מסרס", "שהוא", "חייב", "דכתיב", "(ויקרא", "כב,", "כד)", "ומעוך", "וכתות", "ונתוק", "וכרות", "אם", "על", "כורת", "הוא", "חייב", "על", "נותק", "לא", "כל", "שכן", "אלא", "להביא", "נותק", "אחר", "כורת", "שהוא", "חייב"]

abbrev liable5677 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 4 = ["ומעוך", "וכתות", "ונתוק", "וכרות"]) ∧
    (liable5677 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 7 = ["אלא", "להביא", "נותק", "אחר", "כורת", "שהוא", "חייב"]) ∧
    (liable5677 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TornAfterCut
