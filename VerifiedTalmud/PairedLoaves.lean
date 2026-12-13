import VerifiedTalmud.Catalog

namespace Talmud.PairedLoaves
open Catalog

/- SOURCE: Menachot 14b:20.
MODELING: Compare eligibility of the first item under the communal unity rule and the independent treatment. Hold other defects absent. -/

def unity (p : Person) (firstPure : Prop) (secondPure : Prop) := p=«rabbi-yehudah-b-ilai» ∧ firstPure ∧ secondPure

def independent (firstPure : Prop) := firstPure

theorem extraLoss (firstPure : Prop) (secondPure : Prop) : independent firstPure ∧ ¬unity «rabbi-yehudah-b-ilai» firstPure secondPure ↔ firstPure ∧ ¬secondPure := by
  unfold unity independent at *
  grind

theorem pairSymmetry (firstPure : Prop) (secondPure : Prop) : (unity «rabbi-yehudah-b-ilai» firstPure secondPure ↔ unity «rabbi-yehudah-b-ilai» secondPure firstPure) ∧ (¬(firstPure ↔ secondPure) → ¬unity «rabbi-yehudah-b-ilai» firstPure secondPure) := by
  unfold unity at *
  grind

end Talmud.PairedLoaves
