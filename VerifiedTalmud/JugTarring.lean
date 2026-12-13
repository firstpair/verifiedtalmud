import VerifiedTalmud.Catalog

namespace Talmud.JugTarring
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:4:3.
MODELING: Abbahu’s observation removes the suspected vinegar during tarring. Compare this concern with the new versus old distinction. -/

def observation (p : Person) (tar : Prop) (vinegar : Prop) := p=«rabbi-abahu» ∧ (tar → ¬vinegar)

def concern (tar : Prop) (vinegar : Prop) := tar ∧ vinegar

def test (fresh : Prop) (tar : Prop) (vinegar : Prop) := fresh ∧ ¬(tar ∧ vinegar)

theorem ageDecisive (fresh : Prop) (tar : Prop) (vinegar : Prop) : observation «rabbi-abahu» tar vinegar → (test fresh tar vinegar ↔ fresh) := by
  unfold observation test at *
  grind

theorem oldCountercase (fresh : Prop) (tar : Prop) (vinegar : Prop) : observation «rabbi-abahu» tar vinegar → ¬fresh → ¬concern tar vinegar ∧ ¬test fresh tar vinegar := by
  unfold observation concern test at *
  grind

end Talmud.JugTarring
