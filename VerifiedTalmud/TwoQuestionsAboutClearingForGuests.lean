import VerifiedTalmud.Catalog
/-! 127a:8. Model proportional clearing by repeating either suggested allowance per guest. This illustrates the alternatives without resolving the question. Under proportional clearing, one worker moving the combined allowance moves as much as a guest moving one share and the remaining guests moving theirs. -/
namespace Talmud.TwoQuestionsAboutClearingForGuests
open Catalog

def words : List String := ["איבעיא", "להו", "הני", "ארבע", "וחמש", "דקאמר", "אע\"ג", "דאית", "ליה", "אורחין", "טובא", "או", "דילמא", "הכל", "לפי", "האורחין", "ואת\"ל", "הכל", "לפי", "האורחין", "חד", "גברא", "מפני", "לכולהו", "או", "דילמא", "גברא", "גברא", "מפני", "לנפשיה"]

abbrev allowance157 (fixed guests : Nat) := fixed * guests

theorem textualCase (g : Nat) :
    ((words.drop 2).take 14 = ["הני", "ארבע", "וחמש", "דקאמר", "אע\"ג", "דאית", "ליה", "אורחין", "טובא", "או", "דילמא", "הכל", "לפי", "האורחין"]) ∧
    ((4 < allowance157 4 g ↔ 1 < g) ∧ (5 < allowance157 5 g ↔ 1 < g)) := by
  refine ⟨by decide, ?_⟩
  unfold allowance157; omega

theorem consequence (a g : Nat) :
    ((words.drop 16).take 14 = ["ואת\"ל", "הכל", "לפי", "האורחין", "חד", "גברא", "מפני", "לכולהו", "או", "דילמא", "גברא", "גברא", "מפני", "לנפשיה"]) ∧
    (allowance157 a (g+1) = a + allowance157 a g) := by
  refine ⟨by decide, ?_⟩
  simp [allowance157, Nat.mul_succ, Nat.add_comm]

end Talmud.TwoQuestionsAboutClearingForGuests
