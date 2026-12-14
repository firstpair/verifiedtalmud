import VerifiedTalmud.Catalog
/-! 49b:9–10. Count the man and his brother’s widow. Each flag records that one party spoke in the holy tongue. -/
namespace Talmud.HalitzahHolyTongue
open Catalog

def paragraph9 : List String := ["ולאפוקי", "ממצות", "חליצה", "דתנן", "מצות", "חליצה", "בא", "הוא", "ויבמתו", "לפני", "בית", "דין", "היו", "נותנין", "לו", "עצה", "ההוגנת", "לו", "שנאמר", "(דברים", "כה,", "ח)", "וקראו", "לו", "זקני", "עירו", "ודברו", "אליו"]
def paragraph10 : List String := ["והיא", "אומרת", "(דברים", "כה,", "ז)", "מאן", "יבמי", "וגו'", "והוא", "אומר", "לא", "חפצתי", "לקחתה", "ובלשון", "הקדש", "היו", "אומרין"]

def words : List String := paragraph9 ++ paragraph10
abbrev valid (holyTongue : Bool) := holyTongue

theorem textualCase (h y : Nat) :
    ((words.drop 6).take 6 = ["בא", "הוא", "ויבמתו", "לפני", "בית", "דין"]) ∧
    (h = 1 → y = 1 → h + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    ((words.drop 36).take 9 = ["והוא", "אומר", "לא", "חפצתי", "לקחתה", "ובלשון", "הקדש", "היו", "אומרין"]) ∧
    ((valid a && valid b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HalitzahHolyTongue
