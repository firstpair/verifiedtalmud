import VerifiedTalmud.Catalog
/-! 81a:7–8. Seven days stand for the clean days counted; retroactive impurity voids all of them, impurity from now voids none, not even its own day. It is retroactive only by rabbinic law. The first flag marks rabbinic law, the second Torah law. -/
namespace Talmud.NeitherTheDaysNorItsOwnDay
open Catalog

def paragraph7 : List String := ["ממה", "נפשך", "אי", "קסבר", "למפרע", "הוא", "מטמא", "אפילו", "כולהו", "נסתור", "אי", "קסבר", "מכאן", "ולהבא", "הוא", "מטמא", "יומו", "נמי", "לא", "נסתור", "אלא", "אימא", "לא", "יסתור", "ולא", "יומו"]
def paragraph8 : List String := ["וא\"ל", "רבי", "יוסי", "קאי", "כוותך", "והא", "רבי", "יוסי", "אומר", "מטמאין", "משכב", "ומושב", "למפרע", "אלא", "לאו", "שמע", "מינה", "מטמא", "למפרע", "מדרבנן", "ש\"מ"]

def words : List String := paragraph7 ++ paragraph8
abbrev voidsDays (retroactive : Bool) (days : Nat) : Nat := if retroactive then days else 0
abbrev retroactiveImpurity (rabbinic torahLaw : Bool) := rabbinic && !torahLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 31).take 4 = ["והא", "רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 8 = ["אי", "קסבר", "למפרע", "הוא", "מטמא", "אפילו", "כולהו", "נסתור"]) ∧
    (voidsDays true 7 = 7 ∧ voidsDays false 7 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 7 = ["אלא", "לאו", "שמע", "מינה", "מטמא", "למפרע", "מדרבנן"]) ∧
    (retroactiveImpurity true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NeitherTheDaysNorItsOwnDay
