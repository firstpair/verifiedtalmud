import VerifiedTalmud.Catalog
/-! 5a:5–6. Read the first baraita in the case without need. Collection of water is distinct from cleaning, which remains available for the public. In the comparison with need, an individual can clean and the public can dig. The model isolates these two operations. -/
namespace Talmud.CisternWorkAndNeed
open Catalog

def paragraph5 : List String := ["דכוותה", "גבי", "יחיד", "שאין", "יחיד", "צריך", "להם", "חטיטה", "מי", "שרי", "והתניא", "בורות", "שיחין", "ומערות", "של", "יחיד", "כונסין", "מים", "לתוכן", "אבל", "לא", "חוטטין", "ולא", "שפין", "את", "סדקיהן", "ושל", "רבים", "חוטטין", "אותן", "ושפין", "את", "סדקיהן"]
def paragraph6 : List String := ["ואלא", "מאי", "בשיחיד", "צריך", "להם", "דכוותה", "גבי", "רבים", "בשרבים", "צריכין", "להם", "חפירה", "מי", "אסיר", "והתניא", "בורות", "שיחין", "ומערות", "של", "יחיד", "כונסין", "מים", "לתוכן", "וחוטטין", "אותן", "אבל", "לא", "שפין", "את", "סדקיהן", "ולא", "חוטטין", "לתוכן", "ולא", "סדין", "אותן", "בסיד", "ושל", "רבים", "חופרין", "אותן", "וסדין", "אותן", "בסיד"]

def words : List String := paragraph5 ++ paragraph6
def mayClean (communal needed : Bool) := communal || needed
def mayDig (communal needed : Bool) := communal && needed

theorem textualCase (publicUse : Bool) :
    ((words.drop 16).take 6 = ["כונסין", "מים", "לתוכן", "אבל", "לא", "חוטטין"] ∧
     (words.drop 26).take 4 = ["ושל", "רבים", "חוטטין", "אותן"]) ∧
    (mayClean publicUse false = publicUse) := by
  refine ⟨by decide, ?_⟩
  cases publicUse <;> decide

theorem consequence (publicUse : Bool) :
    ((words.drop 35).take 3 = ["בשיחיד", "צריך", "להם"] ∧
     (words.drop 70).take 4 = ["ושל", "רבים", "חופרין", "אותן"]) ∧
    (mayClean publicUse true = true ∧ mayDig publicUse true = publicUse) := by
  refine ⟨by decide, ?_⟩
  cases publicUse <;> decide

end Talmud.CisternWorkAndNeed
