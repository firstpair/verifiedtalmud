import VerifiedTalmud.Catalog

namespace Talmud.PartitionWitness
open Catalog
set_option autoImplicit false

def establish (p : Person) (a d w : Prop) := p=«rav-ashi» ∧ (a ∧ (d → w))

theorem uncontested (a w : Prop) : (establish «rav-ashi» a False w ∧ ¬ establish «rav-ashi» a True w) ↔ a ∧ ¬w := by
  unfold establish at *
  grind

theorem notConstitutive (a d : Prop) : (establish «rav-ashi» a d True ∧ ¬ establish «rav-ashi» a d False) ↔ a ∧ d := by
  unfold establish at *
  grind

end Talmud.PartitionWitness
