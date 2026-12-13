import VerifiedTalmud.Catalog

namespace Talmud.MinorityRenewal
open Catalog
set_option autoImplicit false

def covered (p : Person) (r a m : Prop) := p=«shmuel-(amora)» ∧ (r ∨ ¬a ∨ m)

theorem gap (r a m : Prop) : ¬covered «shmuel-(amora)» r a m ↔ ¬r ∧ a ∧ ¬m := by
  unfold covered at *
  grind

theorem newAct (r a : Prop) : (covered «shmuel-(amora)» r a True ∧ ¬covered «shmuel-(amora)» r a False) ↔ a ∧ ¬r := by
  unfold covered at *
  grind

end Talmud.MinorityRenewal
