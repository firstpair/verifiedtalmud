import VerifiedTalmud.Catalog
/-! 17b:7–8. Assume otherwise qualifying uninterrupted possession. The question treats failure to establish the presumption below the threshold as obvious. At this point the question has introduced no difference in qualifying years between the two cases. Further qualifications remain open. -/
namespace Talmud.ThePresumptionChallengeRepeatedForTheFather
open Catalog

def paragraph7 : List String := ["אי", "דאכלה", "שני", "חזקה", "אמאי", "לא", "מהימן", "ואי", "דלא", "אכלה", "שני", "חזקה", "פשיטא", "דלא", "מהימן"]
def paragraph8 : List String := ["אי", "הכי", "גבי", "אביו", "נמי", "אי", "דאכלה", "שני", "חזקה", "אמאי", "לא", "מהימן", "ואי", "דלא", "אכלה", "שני", "חזקה", "פשיטא", "דלא", "מהימן"]

def words : List String := paragraph7 ++ paragraph8
abbrev presumed (years : Nat) := 3 ≤ years
abbrev initialTest (father : Bool) (years : Nat) := if father then presumed years else 3 ≤ years

theorem textualCase (y : Nat) :
    ((words.drop 0).take 15 = ["אי", "דאכלה", "שני", "חזקה", "אמאי", "לא", "מהימן", "ואי", "דלא", "אכלה", "שני", "חזקה", "פשיטא", "דלא", "מהימן"]) ∧
    (¬ presumed y ↔ y ≤ 2) := by
  refine ⟨by decide, ?_⟩
  unfold presumed
  omega

theorem consequence (y : Nat) :
    ((words.drop 15).take 5 = ["אי", "הכי", "גבי", "אביו", "נמי"] ∧
     (words.drop 20).take 7 = ["אי", "דאכלה", "שני", "חזקה", "אמאי", "לא", "מהימן"]) ∧
    (initialTest true y ↔ initialTest false y) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.ThePresumptionChallengeRepeatedForTheFather
