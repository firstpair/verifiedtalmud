import VerifiedTalmud.Catalog
/-! 30b:15. The Gemara proposes: he served two of six years and four remain, so he repays four; he served four and two remain, so he repays two. The number is the years served in a six-year term; years owed and served always sum to six. -/
namespace Talmud.RemainingYearsOfTheHebrewSlave
open Catalog

def words : List String := ["ואימא", "היכא", "דעבד", "תרתי", "ופיישי", "ארבעי", "ליתב", "ליה", "ארבע", "מכסף", "מקנתו", "והיכא", "דעבד", "ארבע", "ופיישי", "תרתי", "ליתב", "ליה", "תרתי", "כפי", "שניו"]

abbrev yearsOwed (served : Nat) : Nat := 6 - served

theorem textualCase  :
    ((words.drop 1).take 8 = ["היכא", "דעבד", "תרתי", "ופיישי", "ארבעי", "ליתב", "ליה", "ארבע"]) ∧
    (yearsOwed 2 = 4 ∧ yearsOwed 4 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Nat) :
    ((words.drop 11).take 8 = ["והיכא", "דעבד", "ארבע", "ופיישי", "תרתי", "ליתב", "ליה", "תרתי"]) ∧
    (s ≤ 6 → yearsOwed s + s = 6) := by
  refine ⟨by decide, ?_⟩
  unfold yearsOwed
  omega

end Talmud.RemainingYearsOfTheHebrewSlave
