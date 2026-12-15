import VerifiedTalmud.Catalog
/-! 15b:9. Model the parallel wording of the exposition alone. The Hebrew reads Elazar and the aligned English reads Eliezer, so leave the identity unresolved. Track necessary preparations in this reading without inferring the final practical rule. -/
namespace Talmud.BakingAndCookingInTheVerse
open Catalog

def words : List String := ["ותנא", "מייתי", "לה", "מהכא", "(שמות", "טז,", "כג)", "את", "אשר", "תאפו", "אפו", "ואת", "אשר", "תבשלו", "בשלו", "מכאן", "אמר", "רבי", "אלעזר", "אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל", "מכאן", "סמכו", "חכמים", "לערובי", "תבשילין", "מן", "התורה"]

abbrev basis (baking baked cooked : Bool) := if baking then baked else cooked

theorem textualCase (b c : Bool) :
    ((words.drop 7).take 8 = ["את", "אשר", "תאפו", "אפו", "ואת", "אשר", "תבשלו", "בשלו"] ∧
     (words.drop 19).take 10 = ["אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל"]) ∧
    (basis true b c ≠ basis false b c ↔ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (b c : Bool) :
    ((words.drop 19).take 10 = ["אין", "אופין", "אלא", "על", "האפוי", "ואין", "מבשלין", "אלא", "על", "המבושל"] ∧
     (words.drop 29).take 7 = ["מכאן", "סמכו", "חכמים", "לערובי", "תבשילין", "מן", "התורה"]) ∧
    ((basis true b c && basis false b c) = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.BakingAndCookingInTheVerse
