import VerifiedTalmud.Catalog
/-! 74a:3–4. The flag marks later witnesses who concede the injury; the numbers are an illustrative slave value and eye value. Without the concession the first witnesses owe the master the whole slave. Then only the difference in the order of injuries is at stake, here modeled as the value of the eye. -/
namespace Talmud.ConcededInjuryAndConspiringWitnesses
open Catalog

def paragraph3 : List String := ["היכי", "דמי", "אי", "דלא", "קא", "מודו", "להו", "בתראי", "בחבלא", "כלל", "דמי", "כוליה", "עבד", "לרב", "בעי", "שלומי", "ליה"]
def paragraph4 : List String := ["אלא", "פשיטא", "דקא", "מודו", "כולהו", "בחבלא"]

def words : List String := paragraph3 ++ paragraph4
abbrev payment (concedeInjury : Bool) (slaveValue eyeValue : Nat) : Nat := if concedeInjury then eyeValue else slaveValue

theorem textualCase  :
    ((words.drop 10).take 7 = ["דמי", "כוליה", "עבד", "לרב", "בעי", "שלומי", "ליה"]) ∧
    (payment false 100 30 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["אלא", "פשיטא", "דקא", "מודו", "כולהו", "בחבלא"]) ∧
    (payment true 100 30 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcededInjuryAndConspiringWitnesses
