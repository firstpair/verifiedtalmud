import VerifiedTalmud.Catalog
/-! 74a:6–7. The objection takes the master to be free of prior liability. Track exposure for emancipation separately from any damages. Compare days relative to an original report of day two. Earlier dating leaves open whether liability had already been established. -/
namespace Talmud.DatingTheLaterWitnessesAccount
open Catalog

def paragraph6 : List String := ["והיכי", "דמי", "אי", "דקא", "מאחרי", "אחורי", "הני", "בתראי", "אכתי", "דמי", "עבד", "לרב", "בעי", "שלומי"]
def paragraph7 : List String := ["דכי", "מחייבי", "ליה", "לגברא", "אכתי", "גברא", "לאו", "בר", "חיובא", "הוא", "אלא", "דקא", "מקדמי", "קדומי", "הני", "בתראי"]

def words : List String := paragraph6 ++ paragraph7
abbrev predates (secondDate firstDate : Nat) := secondDate < firstDate
abbrev slaveValueAtIssue (alreadyBound : Bool) := !alreadyBound

theorem textualCase (bound : Bool) :
    ((words.drop 2).take 12 = ["אי", "דקא", "מאחרי", "אחורי", "הני", "בתראי", "אכתי", "דמי", "עבד", "לרב", "בעי", "שלומי"]) ∧
    (slaveValueAtIssue bound = true ↔ bound = false) := by
  refine ⟨by decide, ?_⟩
  cases bound <;> decide

theorem consequence  :
    ((words.drop 18).take 6 = ["אכתי", "גברא", "לאו", "בר", "חיובא", "הוא"] ∧
     (words.drop 24).take 6 = ["אלא", "דקא", "מקדמי", "קדומי", "הני", "בתראי"]) ∧
    (predates 1 2 ∧ ¬ predates 2 2 ∧ ¬ predates 3 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DatingTheLaterWitnessesAccount
