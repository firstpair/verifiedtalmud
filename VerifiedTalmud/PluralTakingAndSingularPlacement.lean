import VerifiedTalmud.Catalog
/-! 72b:18–19. The argument illustrates the singular with one participant and the plural with two. Matching forms yield equal counts for the two stages. The cited combination permits two to take and one to place. It supplies an example without imposing a universal exact headcount. -/
namespace Talmud.PluralTakingAndSingularPlacement
open Catalog

def paragraph18 : List String := ["אי", "הכי", "אשה", "נמי", "ונתן", "ולא", "ונתנה", "ורבנן", "אי", "כתיב", "ולקח", "ונתן", "הוה", "אמינא", "שקיל", "חד", "ויהיב", "חד", "כתב", "רחמנא", "ולקחו"]
def paragraph19 : List String := ["ואי", "כתב", "רחמנא", "ולקחו", "ונתנו", "ה\"א", "דשקלי", "תרי", "ויהבי", "תרי", "כתב", "רחמנא", "ולקחו", "ונתן", "דאפי'", "שקלי", "תרי", "ויהיב", "חד"]

def words : List String := paragraph18 ++ paragraph19
abbrev counts (pluralTake pluralPlace : Bool) := (if pluralTake then 2 else 1, if pluralPlace then 2 else 1)

theorem textualCase  :
    ((words.drop 8).take 4 = ["אי", "כתיב", "ולקח", "ונתן"] ∧
     (words.drop 21).take 5 = ["ואי", "כתב", "רחמנא", "ולקחו", "ונתנו"]) ∧
    (counts false false = (1,1) ∧ counts true true = (2,2)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["כתב", "רחמנא", "ולקחו", "ונתן"] ∧
     (words.drop 36).take 4 = ["שקלי", "תרי", "ויהיב", "חד"]) ∧
    (counts true false = (2,1) ∧ (counts true false).1 > (counts true false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PluralTakingAndSingularPlacement
