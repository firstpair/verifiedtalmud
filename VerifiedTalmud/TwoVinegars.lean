import VerifiedTalmud.Catalog

namespace Talmud.TwoVinegars
open Catalog

/- SOURCE: Pesachim 42b:5–6.
MODELING: Use Nahman bar Yitzhak's barley prerequisites for earlier Judean and later Edomite vinegar. Labels do not entail different processes. -/

def report (p : Person) (former : Prop) (latter : Prop) (barleyOld : Prop) (barleyNew : Prop) := p=«rav-nahman-b-yitzhak» ∧ (former → barleyOld) ∧ (latter → barleyNew)

theorem detectingAMissingIngredient (former : Prop) (latter : Prop) (barleyOld : Prop) (barleyNew : Prop) : report «rav-nahman-b-yitzhak» former latter barleyOld barleyNew → former → latter → ¬(¬barleyOld ∨ ¬barleyNew) := by
  unfold report at *
  grind

theorem batchIdentification (former : Prop) (latter : Prop) (barleyOld : Prop) (barleyNew : Prop) : report «rav-nahman-b-yitzhak» former latter barleyOld barleyNew → former ∨ latter → ¬barleyOld → latter ∧ ¬former ∧ barleyNew := by
  unfold report at *
  grind

end Talmud.TwoVinegars
