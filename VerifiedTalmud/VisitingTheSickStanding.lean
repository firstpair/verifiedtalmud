import VerifiedTalmud.Catalog
/-! 39a:3–5. The patient’s property is forbidden to the visitor; sitting is a benefit he can avoid by standing. The first flag marks a forbidden benefit, the second that standing is possible. They speak of different vows: the mishna of the visitor’s property forbidden to the patient, the baraita of the reverse. The flags mark each reading. -/
namespace Talmud.VisitingTheSickStanding
open Catalog

def paragraph3 : List String := ["עולא", "אמר", "לעולם", "בשנכסי", "חולה", "אסורין", "על", "המבקר", "וכגון", "דלא", "אדריה", "מן", "חיותיה", "אי", "הכי", "אפילו", "יושב", "נמי", "הא", "אפשר", "בעמידה"]
def paragraph4 : List String := ["מיתיבי", "חלה", "הוא", "נכנס", "לבקרו", "חלה", "בנו", "שואלו", "בשוק", "בשלמא", "לעולא", "דאמר", "בשנכסי", "חולה", "אסורין", "על", "המבקר", "וכגון", "דלא", "אדריה", "מן", "חיותיה", "שפיר"]
def paragraph5 : List String := ["אלא", "לשמואל", "דאמר", "בשנכסי", "מבקר", "אסורין", "על", "החולה", "מאי", "שנא", "הוא", "ומאי", "שנא", "בנו", "אמר", "לך", "מתניתין", "בשנכסי", "מבקר", "אסורין", "על", "החולה", "ברייתא", "בשנכסי", "חולה", "אסורין", "על", "המבקר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev maySit (visitorWouldBenefit canStand : Bool) := !visitorWouldBenefit || !canStand
abbrev casesDiffer (mishnaVisitorsProperty baraitaPatientsProperty : Bool) := mishnaVisitorsProperty && baraitaPatientsProperty

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["עולא", "אמר", "לעולם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 44).take 3 = ["אלא", "לשמואל", "דאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 3 = ["הא", "אפשר", "בעמידה"]) ∧
    (maySit true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 60).take 12 = ["מתניתין", "בשנכסי", "מבקר", "אסורין", "על", "החולה", "ברייתא", "בשנכסי", "חולה", "אסורין", "על", "המבקר"]) ∧
    (casesDiffer true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VisitingTheSickStanding
