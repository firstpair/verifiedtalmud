import VerifiedTalmud.Catalog
/-! 143a:11. Locate the reason within the first clause before the second variety enters. The second clause ends with prohibition and the sole causal marker is earlier. No converse about all pits is assumed. -/
namespace Talmud.PitsOfTwoDateVarieties
open Catalog

def words : List String := ["הני", "גרעינין", "דתמרי", "ארמייתא", "שרו", "לטלטולינהו", "הואיל", "וחזיין", "אגב", "אמן", "ודפרסייתא", "אסור"]

abbrev earlier65 (x y : String) := words.idxOf x < words.idxOf y ∧ words.idxOf y < words.length

theorem textualCase  :
    ((words.drop 3).take 7 = ["ארמייתא", "שרו", "לטלטולינהו", "הואיל", "וחזיין", "אגב", "אמן"]) ∧
    (earlier65 "ארמייתא" "שרו" ∧ earlier65 "שרו" "הואיל" ∧ earlier65 "אמן" "ודפרסייתא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["שרו", "לטלטולינהו"] ∧
     (words.drop 10).take 2 = ["ודפרסייתא", "אסור"]) ∧
    (words.count "הואיל" = 1 ∧ earlier65 "הואיל" "ודפרסייתא" ∧ words.idxOf "ודפרסייתא" + 2 = words.length ∧ words.getLast? = some "אסור") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitsOfTwoDateVarieties
