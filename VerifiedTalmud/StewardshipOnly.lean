import VerifiedTalmud.Catalog

namespace Talmud.StewardshipOnly
open Catalog

/- SOURCE: Bava Batra 150b:5.
MODELING: Model Shmuel’s all-property deed by the value controlled and ownership acquired under that instrument alone. Other ownership is measured separately and additively. -/

def steward (p : Person) (total : Nat) (control : Nat) (owned : Nat) := p=«shmuel-(amora)» ∧ control=total ∧ owned=0

theorem mistakenValuation (total : Nat) (control : Nat) (owned : Nat) (other : Nat) : steward «shmuel-(amora)» total control owned → other+control-(other+owned)=total := by
  unfold steward at *
  grind

theorem inversion (total : Nat) (control : Nat) (owned : Nat) (other : Nat) : steward «shmuel-(amora)» total control owned → ∀ k : Nat, (k≤other+control ∧ other+owned<k ↔ other<k ∧ k≤other+total) := by
  unfold steward at *
  grind

end Talmud.StewardshipOnly
