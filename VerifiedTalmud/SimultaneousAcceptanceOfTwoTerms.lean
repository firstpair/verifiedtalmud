import VerifiedTalmud.Catalog
/-! 18a:9–10. Assume the first term has been dissolved. The simultaneous undertaking supplies two successive terms without requiring a separately made second vow. Exhibit the reply as a countermodel to the proposed proof. -/
namespace Talmud.SimultaneousAcceptanceOfTwoTerms
open Catalog

def paragraph9 : List String := ["לימא", "מסייע", "ליה", "מי", "שנדר", "שתי", "נזירות", "ומנה", "את", "הראשונה", "והפריש", "קרבן", "ונשאל", "עליה", "עלתה", "לו", "שניה", "בראשונה"]
def paragraph10 : List String := ["כגון", "שקיבל", "עליו", "שתי", "נזירות", "בבת", "אחת"]

def words : List String := paragraph9 ++ paragraph10
abbrev secondCredit (simultaneous laterValid : Bool) := simultaneous || laterValid

theorem textualCase (v : Bool) :
    ((words.drop 3).take 7 = ["מי", "שנדר", "שתי", "נזירות", "ומנה", "את", "הראשונה"] ∧
     (words.drop 12).take 6 = ["ונשאל", "עליה", "עלתה", "לו", "שניה", "בראשונה"] ∧
     (words.drop 18).take 7 = ["כגון", "שקיבל", "עליו", "שתי", "נזירות", "בבת", "אחת"]) ∧
    (secondCredit true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    ((words.drop 14).take 4 = ["עלתה", "לו", "שניה", "בראשונה"] ∧
     (words.drop 21).take 4 = ["שתי", "נזירות", "בבת", "אחת"]) ∧
    (∃ s v : Bool, secondCredit s v = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SimultaneousAcceptanceOfTwoTerms
