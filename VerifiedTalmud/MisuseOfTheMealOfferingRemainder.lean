import VerifiedTalmud.Catalog
/-! 9a:14–15. The first flag marks that the handful has been offered, the second that the part used is the remainder. Before the handful is offered, misuse applies to every part. After the handful is offered there is no misuse in the remainder, which the priests eat, but there is in the handful until it goes out to the place of ashes. -/
namespace Talmud.MisuseOfTheMealOfferingRemainder
open Catalog

def paragraph14 : List String := ["המנחות", "מועלין", "בהן", "משהוקדשו", "קדשו", "בכלי", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה"]
def paragraph15 : List String := ["קרב", "הקומץ", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ואין", "מועלין", "בשירים", "אבל", "מועלין", "בקומץ", "עד", "שיצא", "לבית", "הדשן"]

def words : List String := paragraph14 ++ paragraph15
abbrev meilahIn (handfulOffered isRemainder : Bool) : Bool := !(handfulOffered && isRemainder)

theorem textualCase (r : Bool) :
    ((words.drop 0).take 4 = ["המנחות", "מועלין", "בהן", "משהוקדשו"]) ∧
    (meilahIn false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 21).take 6 = ["ואין", "מועלין", "בשירים", "אבל", "מועלין", "בקומץ"]) ∧
    (meilahIn true true = false ∧ meilahIn true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MisuseOfTheMealOfferingRemainder
