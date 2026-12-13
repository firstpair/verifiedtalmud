import VerifiedTalmud.Catalog

namespace Talmud.NazirAgency
open Catalog
set_option autoImplicit false

def responsibility (p : Person) (v o : Prop) := (p=«rabbi-meir» ∨ p=«rabbi-yehudah-b-ilai») ∧ o ∨ (p=«rabbi-yose-b-chalafta» ∨ p=«shimon-bar-yochai») ∧ v

theorem grounds (v o : Prop) : (responsibility «rabbi-meir» v o ↔ responsibility «rabbi-yose-b-chalafta» v o) ↔ (v ↔ o) := by
  have a : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  have b : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have d : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold responsibility at *
  grind

theorem counter (v o : Prop) (x : responsibility «rabbi-yehudah-b-ilai» v o) (y : responsibility «shimon-bar-yochai» v o) : responsibility «rabbi-yehudah-b-ilai» False o ∧ ¬responsibility «shimon-bar-yochai» False o ∧ responsibility «shimon-bar-yochai» v False ∧ ¬responsibility «rabbi-yehudah-b-ilai» v False := by
  have a : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  have b : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have d : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold responsibility at *
  grind

end Talmud.NazirAgency
