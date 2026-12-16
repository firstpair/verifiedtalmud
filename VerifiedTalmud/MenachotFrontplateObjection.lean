import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoRepliesConcerningTheFrontplate
/-! 25b:2. Read the baraita at face value with the offering and impurity otherwise eligible. The question initially groups intent about impurity with intent about sprinkling. The objection isolates the individual case. The apparent clash precedes the distinction between the two acts. -/
namespace Talmud.MenachotFrontplateObjection
open Catalog

def words : List String := ["ורמינהי", "על", "מה", "הציץ", "מרצה", "על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "בין", "ביחיד", "בין", "בציבור"]

abbrev broad105 (individual deliberate : Bool) := [true,false].contains individual && [true,false].contains deliberate
abbrev narrow105 (individual deliberate : Bool) := !(individual && deliberate)

abbrev parallelWords := (words.drop 1).take 23

theorem textualCase (p d : Bool) :
    ((words.drop 12).take 4 = ["בין", "בשוגג", "בין", "במזיד"] ∧
     (words.drop 20).take 4 = ["בין", "ביחיד", "בין", "בציבור"] ∧
     parallelWords = ((Talmud.TwoRepliesConcerningTheFrontplate.paragraph8).drop 1).take 23) ∧
    (broad105 p d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 0).take 1 = ["ורמינהי"] ∧
     (words.drop 20).take 4 = ["בין", "ביחיד", "בין", "בציבור"]) ∧
    (broad105 p d ≠ narrow105 p d ↔ p = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.MenachotFrontplateObjection
