import VerifiedTalmud.Catalog

namespace Talmud.OpenWaterEvidence
open Catalog
set_option autoImplicit false

def encounter (p : Person) (w d s : Prop) := p=«rabbi-akiva» ∧ (w ∧ s ∧ (s → ¬d))

theorem counterexample (w d s : Prop) (x : encounter «rabbi-akiva» w d s) : ¬(w → d) ∧ ¬d := by
  unfold encounter at *
  grind

theorem evidence (w d s : Prop) (x : encounter «rabbi-akiva» w d s) : ¬encounter «rabbi-akiva» w True s ∧ ¬(s → d) := by
  unfold encounter at *
  grind

end Talmud.OpenWaterEvidence
