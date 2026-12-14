import VerifiedTalmud.Catalog

namespace Talmud.HouseholdGrainChain
open Catalog
set_option autoImplicit false

def alignment (p : Person) (e g s : Prop) := (p=«rav-yehudah-b-yechezkel» ∧ (s → g)) ∨ (p=«rav-pappa» ∧ (e → s))

theorem combine (e g s : Prop) (x : alignment «rav-yehudah-b-yechezkel» e g s) (y : alignment «rav-pappa» e g s) : (e → g) ∧ (¬g → ¬e) := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-pappa» := by decide
  unfold alignment at *
  grind

theorem gap (e g : Prop) : (alignment «rav-yehudah-b-yechezkel» e g False ∧ alignment «rav-pappa» e g False) ↔ ¬e := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rav-pappa» := by decide
  unfold alignment at *
  grind

end Talmud.HouseholdGrainChain
