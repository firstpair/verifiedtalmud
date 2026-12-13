import VerifiedTalmud.Catalog

namespace Talmud.AgentRemoval
open Catalog
set_option autoImplicit false

def proofCase (p : Person) (b o : Prop) := p=«rav-yeimar» ∧ b ∧ o

theorem gap (b o : Prop) : o ∧ ¬proofCase «rav-yeimar» b o ↔ o ∧ ¬b := by
  unfold proofCase at *
  grind

theorem alternative (b o : Prop) (x : proofCase «rav-yeimar» b o) : o ∧ ¬proofCase «rav-yeimar» (¬b) o := by
  unfold proofCase at *
  grind

end Talmud.AgentRemoval
