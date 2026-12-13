import VerifiedTalmud.Catalog
/-! 85b:1. RULING Compare the status of the surplus in the cited case, not the earnings used for support. -/
namespace Talmud.SurplusEarnings
open Catalog

def opinions : List (Person × Bool) := [(«rabbi-meir»,true),(«rabbi-yohanan-hasandlar»,false)]
def follows : List (Person × Person) := [(«shmuel-(amora)»,«rabbi-yohanan-hasandlar»)]
def ruling (p : Person) (sacred : Bool) := ∃ q, (p,q) ∈ follows ∧ (q,sacred) ∈ opinions

theorem ordinary (b : Bool) : ruling «shmuel-(amora)» b ↔ b = false := by
  simp [ruling,follows,opinions,show «rabbi-yohanan-hasandlar» ≠ «rabbi-meir» by decide]

theorem incompatibility : ¬∃ b, ruling «shmuel-(amora)» b ∧ («rabbi-meir»,b) ∈ opinions := by
  simp [ordinary,opinions,show «rabbi-meir» ≠ «rabbi-yohanan-hasandlar» by decide]

end Talmud.SurplusEarnings
