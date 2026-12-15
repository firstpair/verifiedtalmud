import VerifiedTalmud.Catalog
/-! 10b:4. The gloss includes the entire class of sacred items. It does not by itself set the start of liability. Compare the quoted expression in the verse with the words following the timing question. The next stage of interpretation lies beyond this paragraph. -/
namespace Talmud.ScopeAndTimingOfApproach
open Catalog

def words : List String := ["תלמוד", "לומר", "(ויקרא", "כב,", "ג)", "אמור", "אליהם", "לדורותיכם", "כל", "איש", "אשר", "יקרב", "מכל", "זרעכם", "וגו'", "בכל", "הקדשים", "הכתוב", "מדבר", "יכול", "יהו", "חייבין", "עליהן", "מיד", "תלמוד", "לומר", "אשר", "יקרב"]

abbrev initial := (words.drop 10).take 2
abbrev closing := words.drop 26
abbrev scope := (words.drop 15).take 4

theorem textualCase  :
    ((words.drop 10).take 4 = ["אשר", "יקרב", "מכל", "זרעכם"] ∧
     (words.drop 15).take 4 = ["בכל", "הקדשים", "הכתוב", "מדבר"]) ∧
    (scope = ["בכל","הקדשים","הכתוב","מדבר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 9 = ["יכול", "יהו", "חייבין", "עליהן", "מיד", "תלמוד", "לומר", "אשר", "יקרב"]) ∧
    (initial = ["אשר","יקרב"] ∧ closing = initial) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScopeAndTimingOfApproach
