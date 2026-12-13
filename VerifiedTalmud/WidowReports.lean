import VerifiedTalmud.Catalog

namespace Talmud.WidowReports
open Catalog
set_option autoImplicit false

def oath (p : Person) (nehardea inCourt : Bool) :=
  inCourt = false ∧ (nehardea = false ∨ p = «shmuel-(amora)»)

theorem discriminate (n c : Bool) :
    oath «shmuel-(amora)» n c ∧ ¬oath «rav» n c ↔ n=true ∧ c=false := by
  cases n <;> cases c <;> simp [oath,show «rav» ≠ «shmuel-(amora)» by decide]

theorem robust (p : Person) (c : Bool) :
    (∀ n, oath p n c) ↔ p = «shmuel-(amora)» ∧ c=false := by
  simp [oath,Bool.forall_bool]
  grind

end Talmud.WidowReports
