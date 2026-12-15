import VerifiedTalmud.Catalog
/-! 60a:7–10. The flags mark whether the event is good now, good later, and judged by the present. The silt will improve the land, but now it is bad, so one blesses as for bad. Though the king may later take it, now it is good, so one blesses as for good. -/
namespace Talmud.BadNowGoodNow
open Catalog

def paragraph7 : List String := ["מברך", "על", "הרעה", "כו':"]
def paragraph8 : List String := ["היכי", "דמי", "כגון", "דשקל", "בדקא", "בארעיה", "אף", "על", "גב", "דטבא", "היא", "לדידיה", "דמסקא", "ארעא", "שירטון", "ושבחא", "השתא", "מיהא", "רעה", "היא:"]
def paragraph9 : List String := ["ועל", "הטובה", "כו':"]
def paragraph10 : List String := ["היכי", "דמי", "כגון", "דאשכח", "מציאה", "אף", "על", "גב", "דרעה", "היא", "לדידיה", "דאי", "שמע", "בה", "מלכא", "שקיל", "לה", "מיניה", "השתא", "מיהא", "טובה", "היא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev blessesAsGood (goodNow goodLater judgedNow : Bool) : Bool := if judgedNow then goodNow else goodLater

theorem textualCase (n l : Bool) :
    ((words.drop 20).take 3 = ["השתא", "מיהא", "רעה"]) ∧
    (blessesAsGood false true true = false ∧ blessesAsGood n l false = l) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

theorem consequence (g : Bool) :
    ((words.drop 45).take 3 = ["השתא", "מיהא", "טובה"]) ∧
    (blessesAsGood true false true = true ∧ blessesAsGood g false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BadNowGoodNow
