import VerifiedTalmud.Catalog
/-! 13a:17. The passersby hear the same description as the narrator gave, distinguishing Joseph’s coffin from the Ark of the Divine Presence. The second question asks why the two travel together. The final speech marker introduces the answer continued on 13b. -/
namespace Talmud.TheTwoArksInTheWilderness
open Catalog

def words : List String := ["וכל", "אותן", "שנים", "שהיו", "ישראל", "במדבר", "היו", "שני", "ארונות", "הללו", "אחד", "של", "מת", "ואחד", "של", "שכינה", "מהלכין", "זה", "עם", "זה", "והיו", "עוברין", "ושבין", "אומרים", "מה", "טיבן", "של", "שני", "ארונות", "הללו", "אמרו", "אחד", "של", "מת", "ואחד", "של", "שכינה", "וכי", "מה", "דרכו", "של", "מת", "להלך", "עם", "שכינה", "אמרו"]

abbrev account279 := (words.drop 10).take 6
abbrev answer279 := (words.drop 31).take 6

theorem textualCase  :
    ((words.drop 7).take 9 = ["שני", "ארונות", "הללו", "אחד", "של", "מת", "ואחד", "של", "שכינה"] ∧
     (words.drop 24).take 6 = ["מה", "טיבן", "של", "שני", "ארונות", "הללו"]) ∧
    (account279 = ["אחד","של","מת","ואחד","של","שכינה"] ∧ answer279 = account279) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 9 = ["וכי", "מה", "דרכו", "של", "מת", "להלך", "עם", "שכינה", "אמרו"]) ∧
    (words.drop 37 = ["וכי","מה","דרכו","של","מת","להלך","עם","שכינה","אמרו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoArksInTheWilderness
