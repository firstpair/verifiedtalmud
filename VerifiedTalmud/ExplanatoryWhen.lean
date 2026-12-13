import VerifiedTalmud.Catalog

namespace Talmud.ExplanatoryWhen
open Catalog

/- SOURCE: Eruvin 81b:17–20.
MODELING: Compare Rabbi Yehoshua ben Levi's explanation of the formula with the inference of disagreement from a ruling. No adoption of either argument beyond the question. -/

def explains (p : Person) (wording : Prop) (dispute : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (wording → ¬dispute)

def inference (ruling : Prop) (dispute : Prop) := ruling → dispute

theorem incompatibleSignals (wording : Prop) (ruling : Prop) (dispute : Prop) : explains «rabbi-yehoshua-b-levi» wording dispute → inference ruling dispute → ¬(wording ∧ ruling) := by
  unfold explains inference at *
  grind

theorem whichSignalMustFail (wording : Prop) (ruling : Prop) (dispute : Prop) : wording → ruling → (explains «rabbi-yehoshua-b-levi» wording dispute ↔ ¬inference ruling dispute) := by
  unfold explains inference at *
  grind

end Talmud.ExplanatoryWhen
