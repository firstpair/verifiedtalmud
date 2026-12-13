import VerifiedTalmud.Catalog

namespace Talmud.SoakingTests
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:7:5.
MODELING: Compare Ila’s grain test as reported by Phineas with Yose’s sufficient sign for barley. Restrict both to water. The vinegar case is treated separately. -/

def fermentation (p : Person) (water : Prop) (leavened : Prop) (barred : Prop) := p=«rabbi-ila-jerusalem» ∧ (water → (barred ↔ leavened))

def sign (water : Prop) (split : Prop) (barred : Prop) := water ∧ split → barred

theorem linkRequired (water : Prop) (leavened : Prop) (split : Prop) (barred : Prop) : fermentation «rabbi-ila-jerusalem» water leavened barred → sign water split barred → water → split → leavened := by
  unfold fermentation sign at *
  grind

theorem asymmetricEvidence (water : Prop) (leavened : Prop) (split : Prop) (barred : Prop) : water → fermentation «rabbi-ila-jerusalem» water leavened barred → sign water split barred → (¬leavened → ¬barred ∧ ¬split) ∧ fermentation «rabbi-ila-jerusalem» water True True ∧ sign water False True := by
  unfold fermentation sign at *
  grind

end Talmud.SoakingTests
