import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:1. RULING Compare the status of the surplus in the cited case, not the earnings used for support. -/
namespace Talmud.SurplusEarnings
open Catalog

def opinions : List (Person × Bool) := [(«rabbi-meir»,true),(«rabbi-yohanan-hasandlar»,false)]
def follows : List (Person × Person) := [(«shmuel-(amora)»,«rabbi-yohanan-hasandlar»)]
def ruling (p : Person) (sacred : Bool) := ∃ q, (p,q) ∈ follows ∧ (q,sacred) ∈ opinions

def attribution1 : List String := ["הרי", "זו", "עושה", "ואוכלת", "והמותר", "רבי", "מאיר", "אומר", "הקדש", "רבי", "יוחנן", "הסנדלר", "אומר", "חולין", "ואמר", "שמואל", "הלכה", "כר'", "יוחנן", "הסנדלר", "אלמא", "אין", "אדם", "מקדיש", "דבר", "שלא", "בא", "לעולם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yohanan-hasandlar» then decide ((attribution1.drop 17).take 3 = ["כר'", "יוחנן", "הסנדלר"]) else
  false

theorem ordinary (b : Bool) : (participant «rabbi-yohanan-hasandlar» = true ∧ («shmuel-(amora)»,«rabbi-yohanan-hasandlar») ∈ follows) ∧
    (ruling «shmuel-(amora)» b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  simp [ruling,follows,opinions,show «rabbi-yohanan-hasandlar» ≠ «rabbi-meir» by decide]

theorem incompatibility : (participant «rabbi-yohanan-hasandlar» = true ∧ («shmuel-(amora)»,«rabbi-yohanan-hasandlar») ∈ follows) ∧
    (¬∃ b, ruling «shmuel-(amora)» b ∧ («rabbi-meir»,b) ∈ opinions) := by
  refine ⟨by decide, ?_⟩
  simp [show ∀ b, ruling «shmuel-(amora)» b ↔ b = false from fun b => (ordinary b).2,opinions,show «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» by decide]

end Talmud.SurplusEarnings
