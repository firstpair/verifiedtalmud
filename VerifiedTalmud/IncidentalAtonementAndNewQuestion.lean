import VerifiedTalmud.Catalog
/-! 6a:7–8. Rav Ashi distinguishes incidental atonement from atonement as principal owners. The former witnesses why denial of the latter is insufficient. For an offering with the wrong intention, take failure to discharge the obligation as given. Both answers about atonement remain consistent with that premise alone. -/
namespace Talmud.IncidentalAtonementAndNewQuestion
open Catalog

def paragraph7 : List String := ["מקיבעא", "לא", "מכפרא", "מקופיא", "מכפרא:"]
def paragraph8 : List String := ["איבעיא", "להו", "כיפרו", "על", "מה", "שבאו", "או", "לא", "כיפרו"]

def words : List String := paragraph7 ++ paragraph8
def context6ap5 : List String := ["אמר", "ליה", "רב", "אסי", "לרב", "אשי", "ומינה", "אי", "אמרת", "בשלמא", "קניא", "להו", "היינו", "דחד", "מיהא", "מימר", "אלא", "אי", "אמרת", "לא", "קניא", "להו", "היכי", "מימר"]
def anyAtonement (principal incidental : Bool) := principal || incidental
def wrongIntent (_atoned discharged : Bool) := !discharged
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context6ap5.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["מקיבעא", "לא", "מכפרא", "מקופיא", "מכפרא:"]) ∧
    (anyAtonement false true = true ∧ anyAtonement false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (discharged : Bool) :
    ((words.drop 5).take 9 = ["איבעיא", "להו", "כיפרו", "על", "מה", "שבאו", "או", "לא", "כיפרו"]) ∧
    (wrongIntent true discharged = wrongIntent false discharged ∧ (wrongIntent true discharged = true ↔ discharged = false)) := by
  refine ⟨by decide, ?_⟩
  cases discharged <;> decide

end Talmud.IncidentalAtonementAndNewQuestion
