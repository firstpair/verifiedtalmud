import VerifiedTalmud.Catalog
/-! 23b:4–5. Fix the view under discussion. Distinct means the issuer is not the receiving agent’s master. Model the counterexample to complete exclusion from the legal category, without generalizing to priestly service. -/
namespace Talmud.ReceivingAnotherPersonsManumissionDocument
open Catalog

def paragraph4 : List String := ["ולא", "והא", "עבדא", "דאיהו", "לא", "מצי", "מקבל", "גיטיה", "ושליח", "מצי", "משוי"]
def paragraph5 : List String := ["ולא", "היא", "ישראל", "לא", "שייכי", "בתורת", "קרבנות", "כלל", "עבד", "שייך", "בגיטין", "דתניא", "נראין", "הדברים", "שהעבד", "מקבל", "גיטו", "של", "חבירו", "מיד", "רבו", "של", "חבירו", "אבל", "לא", "מיד", "רבו", "שלו:"]

def words : List String := paragraph4 ++ paragraph5
abbrev receives (other distinctMaster : Bool) := other && distinctMaster

theorem textualCase (d : Bool) :
    ((words.drop 19).take 3 = ["עבד", "שייך", "בגיטין"] ∧
     (words.drop 25).take 14 = ["שהעבד", "מקבל", "גיטו", "של", "חבירו", "מיד", "רבו", "של", "חבירו", "אבל", "לא", "מיד", "רבו", "שלו:"]) ∧
    (receives true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 2).take 6 = ["עבדא", "דאיהו", "לא", "מצי", "מקבל", "גיטיה"] ∧
     (words.drop 11).take 2 = ["ולא", "היא"] ∧
     (words.drop 19).take 3 = ["עבד", "שייך", "בגיטין"]) ∧
    (receives false false ≠ receives true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReceivingAnotherPersonsManumissionDocument
