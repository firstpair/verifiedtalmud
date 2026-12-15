import VerifiedTalmud.Catalog
/-! 19b:13. Two tenses (future and past) times two polarities (will or will not, did or did not) make four. “That I ate” and “that I did not eat”: the past tense alone has two of the four. -/
namespace Talmud.TwoOathsThatAreFour
open Catalog

def words : List String := ["מתני׳", "שבועות", "שתים", "שהן", "ארבע", "שבועה", "שאוכל", "ושלא", "אוכל", "שאכלתי", "ושלא", "אכלתי"]

abbrev oaths (tenses polarities : Nat) : Nat := tenses * polarities

theorem textualCase  :
    ((words.drop 1).take 4 = ["שבועות", "שתים", "שהן", "ארבע"]) ∧
    (oaths 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["שאכלתי", "ושלא", "אכלתי"]) ∧
    (oaths 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoOathsThatAreFour
