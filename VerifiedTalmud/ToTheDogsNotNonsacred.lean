import VerifiedTalmud.Catalog
/-! 58a:2. Throw to dogs. The flag says whether treif. -/
namespace Talmud.ToTheDogsNotNonsacred
open Catalog

def words : List String := ["יכול", "לא", "ישחוט", "ואם", "שחט", "ישליכנו", "לפני", "כלבים", "תלמוד", "לומר", "(שמות", "כב,", "ל)", "לכלב", "תשליכון", "אותו", "אותו", "אתה", "משליך", "לכלב", "ואי", "אתה", "משליך", "חולין", "שנשחטו", "בעזרה"]

abbrev toDogs4391 (treif : Bool) : Bool := treif

theorem textualCase  :
    ((words.drop 13).take 3 = ["לכלב", "תשליכון", "אותו"]) ∧
    (toDogs4391 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ואי", "אתה", "משליך", "חולין", "שנשחטו", "בעזרה"]) ∧
    (toDogs4391 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToTheDogsNotNonsacred
