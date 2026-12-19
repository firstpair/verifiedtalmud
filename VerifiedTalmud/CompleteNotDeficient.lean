import VerifiedTalmud.Catalog
/-! 109b:17. Asked. The flag says whether complete; liable. -/
namespace Talmud.CompleteNotDeficient
open Catalog

def words : List String := ["מה", "היא", "דתניא", "יכול", "המעלה", "פחות", "מכזית", "קומץ", "ופחות", "מכזית", "אימורין", "והמנסך", "פחות", "משלשת", "לוגין", "יין", "[פחות]", "מג'", "לוגין", "מים", "יהא", "חייב", "תלמוד", "לומר", "לעשות", "על", "השלם", "חייב", "ואינו", "חייב", "על", "החסר"]

abbrev liable5189 (complete : Bool) : Bool := complete

theorem textualCase  :
    ((words.drop 3).take 5 = ["יכול", "המעלה", "פחות", "מכזית", "קומץ"]) ∧
    (liable5189 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["על", "השלם", "חייב", "ואינו", "חייב", "על", "החסר"]) ∧
    (liable5189 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompleteNotDeficient
