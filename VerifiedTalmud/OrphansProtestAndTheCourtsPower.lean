import VerifiedTalmud.Catalog
/-! 34a:1–2. The first flag is Rav Naḥman’s own view, the second that the orphans have grown up. The baraita lets them protest; Rav Naḥman says they cannot, or what is the power of the court. The first flag says the matter is monetary, the second that the court acted. The court’s action is upheld in monetary matters, not in a matter of prohibition. -/
namespace Talmud.OrphansProtestAndTheCourtsPower
open Catalog

def paragraph1 : List String := ["יתומין", "שבאו", "לחלוק", "בנכסי", "אביהן", "בית", "דין", "מעמידין", "להן", "אפוטרופוס", "ובוררים", "להן", "חלק", "יפה", "הגדילו", "יכולין", "למחות", "ורב", "נחמן", "דידיה", "אמר", "הגדילו", "אין", "יכולין", "למחות", "דאם", "כן", "מה", "כח", "בית", "דין", "יפה"]
def paragraph2 : List String := ["התם", "ממונא", "הכא", "איסורא"]

def words : List String := paragraph1 ++ paragraph2
abbrev canProtest (nahmanView grownUp : Bool) : Bool := grownUp && !nahmanView
abbrev courtUpheld (monetary courtActed : Bool) : Bool := courtActed && monetary

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 8 = ["ורב", "נחמן", "דידיה", "אמר", "הגדילו", "אין", "יכולין", "למחות"]) ∧
    (canProtest true g = false ∧ canProtest false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 32).take 4 = ["התם", "ממונא", "הכא", "איסורא"]) ∧
    (courtUpheld true c = c ∧ courtUpheld false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.OrphansProtestAndTheCourtsPower
