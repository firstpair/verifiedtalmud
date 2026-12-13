import VerifiedTalmud.Catalog

namespace Talmud.SootyVessel
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 2:2:3.
MODELING: Both formulations can be transmitted under the sages' name. Test the two criteria without adopting the preliminary split in attribution. -/

def strict (sooty : Prop) (earthen : Prop) (usable : Prop) := usable ↔ earthen ∧ ¬sooty

def lenient (earthen : Prop) (usable : Prop) := usable ↔ earthen

theorem indistinguishableWitnesses (sooty : Prop) (earthen : Prop) (usable : Prop) : ¬(strict sooty earthen usable ↔ lenient earthen usable) ↔ earthen ∧ sooty := by
  unfold strict lenient at *
  grind

theorem commonPositive (sooty : Prop) (earthen : Prop) (usable : Prop) : usable → (strict sooty earthen usable ∧ lenient earthen usable ↔ earthen ∧ ¬sooty) := by
  unfold strict lenient at *
  grind

end Talmud.SootyVessel
