import VerifiedTalmud.Catalog

namespace Talmud.HenLoss
open Catalog

/- SOURCE: Pesachim 55b:5–8.
MODELING: On intermediate days compare the two loss thresholds for a hen still within the return window. Keep the window common and take the first three days of sitting as the smaller-loss case. -/

def restore (p : Person) (window : Prop) (seated : Nat) :=
 (p=«rav-huna» ∧ (window ∧ seated>3)) ∨ (p=«rabbi-ammi» ∧ (window))

theorem contrast (window : Prop) (seated : Nat) : restore «rabbi-ammi» window seated ∧ ¬restore «rav-huna» window seated ↔ window ∧ seated≤3 := by
  have ne : «rav-huna» ≠ «rabbi-ammi» := by decide
  unfold restore; grind

theorem intersection (window : Prop) (seated : Nat) : ¬restore «rav-huna» window seated ∧ ¬restore «rabbi-ammi» window seated ↔ ¬window := by
  have ne : «rav-huna» ≠ «rabbi-ammi» := by decide
  unfold restore; grind

end Talmud.HenLoss
