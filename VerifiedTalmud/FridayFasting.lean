import VerifiedTalmud.Catalog
/-! 41a:2–7. DISPUTE Record the two practices and Ulla’s ruling. Restrict the comparison to the Ninth of Av on Friday. -/
namespace Talmud.FridayFasting
open Catalog

def practice : List (Person × Bool) := [(«rabbi-akiva»,false), («rabbi-yose-b-chalafta»,true), («rabban-gamliel»,false)]
def ruling : List (Person × Person) := [(«ulla»,«rabbi-yose-b-chalafta»)]
def supportsRule (p : Person) (b : Bool) := ∃ q, (p,q) ∈ ruling ∧ (q,b) ∈ practice

theorem ullaRule (b : Bool) : supportsRule «ulla» b ↔ b = true := by
  simp [supportsRule,ruling,practice,show «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» by decide,show «rabbi-yose-b-chalafta» ≠ «rabban-gamliel» by decide]

theorem contrast : ¬ ∃ b, («rabbi-akiva»,b) ∈ practice ∧ supportsRule «ulla» b := by
  simp [ullaRule,practice,show «rabbi-akiva» ≠ «rabbi-yose-b-chalafta» by decide]

theorem era (b : Bool) : ((«rabban-gamliel»,b) ∈ practice ↔ («rabbi-akiva»,b) ∈ practice) ∧
    ((«rabbi-yose-b-chalafta»,b) ∈ practice ↔ («rabban-gamliel»,!b) ∈ practice) := by cases b <;> decide

end Talmud.FridayFasting
