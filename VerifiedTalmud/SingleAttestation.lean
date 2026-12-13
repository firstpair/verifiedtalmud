import VerifiedTalmud.Catalog

namespace Talmud.SingleAttestation
open Catalog
set_option autoImplicit false

def concern (p : Person) (a b c : Prop) := (c → a ∧ b) ∧ (p=«shmuel-(amora)» → ¬c)

theorem divide (a b : Prop) : (concern «rav-yehudah-b-yechezkel» a b True ∧ ¬concern «shmuel-(amora)» a b True) ↔ a ∧ b := by
  have distinct : «shmuel-(amora)» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold concern at *
  grind

theorem fixed (a b c : Prop) (x : concern «shmuel-(amora)» a b c) : concern «rav-yehudah-b-yechezkel» a b c ∧ concern «shmuel-(amora)» (¬a) (¬b) c := by
  have distinct : «shmuel-(amora)» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold concern at *
  grind

end Talmud.SingleAttestation
