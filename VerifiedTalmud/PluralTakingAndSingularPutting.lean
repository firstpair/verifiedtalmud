import VerifiedTalmud.Catalog
/-! 43a:12. Both readings begin with the plural taking verb. The plural has medial nun followed by vav where the singular ends in final nun. Restrict the comparison to the two expressly contrasted assignments of participants. The passage admits two taking and one putting. -/
namespace Talmud.PluralTakingAndSingularPutting
open Catalog

def words : List String := ["ואי", "כתב", "רחמנא", "ולקחו", "ונתנו", "הוה", "אמינא", "עד", "דשקלי", "תרי", "ויהבי", "תרי", "כתב", "רחמנא", "ולקחו", "ונתן", "דאפילו", "שקלי", "תרי", "ויהיב", "חד"]

abbrev proposed114 (take put : Nat) := take = 2 ∧ put = 2
abbrev admitted114 (take put : Nat) := proposed114 take put ∨ (take = 2 ∧ put = 1)

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "כתב", "רחמנא", "ולקחו", "ונתנו"] ∧
     (words.drop 12).take 4 = ["כתב", "רחמנא", "ולקחו", "ונתן"]) ∧
    (words[3]? = words[14]? ∧ words[4]!.toList = words[15]!.toList.take 3 ++ ['נ','ו'] ∧ words[15]!.toList.getLast? = some 'ן') := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t p : Nat) :
    ((words.drop 7).take 5 = ["עד", "דשקלי", "תרי", "ויהבי", "תרי"] ∧
     (words.drop 16).take 5 = ["דאפילו", "שקלי", "תרי", "ויהיב", "חד"]) ∧
    ((admitted114 t p ∧ ¬ proposed114 t p) ↔ t = 2 ∧ p = 1) := by
  refine ⟨by decide, ?_⟩
  unfold admitted114 proposed114
  omega

end Talmud.PluralTakingAndSingularPutting
