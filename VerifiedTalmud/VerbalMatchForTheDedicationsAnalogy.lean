import VerifiedTalmud.Catalog
/-! 32a:17–19. Compare the proposed allocation with the objection that reverses it. Dedications and tithe share geula. The firstborn verse uses pediya. Impose the wording criterion of this answer. -/
namespace Talmud.VerbalMatchForTheDedicationsAnalogy
open Catalog

def paragraph17 : List String := ["בכור", "נמי", "נילף", "גאולה", "גאולה", "מחרמים", "דמעשר", "מפני", "דבכור", "לא", "מפני"]
def paragraph18 : List String := ["ומאי", "חזית", "דלא", "תפדה", "דבכור", "לגופיה", "ודמעשר", "לאפנויי", "ואימא", "דמעשר", "לגופיה", "דבכור", "לאפנויי"]
def paragraph19 : List String := ["דנין", "גאולה", "מגאולה", "ואין", "דנין", "פדייה", "מגאולה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
inductive Offering where | tithe | firstborn deriving DecidableEq
open Offering
abbrev freeTerm (reverse : Bool) (o : Offering) := if reverse then o = firstborn else o = tithe
abbrev matchesWord (o : Offering) := o = tithe

theorem textualCase (o : Offering) :
    ((words.drop 6).take 5 = ["דמעשר", "מפני", "דבכור", "לא", "מפני"] ∧
     (words.drop 19).take 5 = ["ואימא", "דמעשר", "לגופיה", "דבכור", "לאפנויי"]) ∧
    (freeTerm true o ↔ ¬ freeTerm false o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (r : Bool) (o : Offering) :
    ((words.drop 24).take 7 = ["דנין", "גאולה", "מגאולה", "ואין", "דנין", "פדייה", "מגאולה"]) ∧
    ((freeTerm r o ∧ matchesWord o) ↔ r = false ∧ o = tithe) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

end Talmud.VerbalMatchForTheDedicationsAnalogy
