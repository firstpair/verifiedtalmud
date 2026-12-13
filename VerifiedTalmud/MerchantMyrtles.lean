import VerifiedTalmud.Catalog

namespace Talmud.MerchantMyrtles
open Catalog

/- SOURCE: Sukkah 30b:1–4.
MODELING: Compare acquisition by despair plus transfer with the proposed alternative of binding. Model only this stage before the suggestion of a name change. -/

def merchantMyrtles (despair : Prop) (transfer : Prop) (bound : Prop) (reversible : Prop) := (despair ∧ transfer) ∨ (bound ∧ ¬reversible)

theorem criterion (despair : Prop) (bound : Prop) : ¬merchantMyrtles despair False bound True := by
  unfold merchantMyrtles at *
  grind

theorem consequence (despair : Prop) (transfer : Prop) (bound : Prop) (reversible : Prop) : merchantMyrtles despair transfer bound reversible ∧ ¬(despair ∧ transfer) ↔ bound ∧ ¬reversible ∧ (¬despair ∨ ¬transfer) := by
  unfold merchantMyrtles at *
  grind

end Talmud.MerchantMyrtles
