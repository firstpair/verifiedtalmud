import VerifiedTalmud.Catalog

namespace Talmud.ChamberFundingReports
open Catalog
set_option autoImplicit false

def newLevy (p : Person) (f : Prop) := (p=«rabbi-yehudah-b-ilai» ∧ f) ∨ (p=«shimon-bar-yochai» ∧ ¬f)

theorem stable (f : Prop) : (newLevy «rabbi-yehudah-b-ilai» f ↔ ¬newLevy «shimon-bar-yochai» f) ∧ (newLevy «rabbi-yehudah-b-ilai» f ↔ newLevy «shimon-bar-yochai» (¬f)) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold newLevy at *
  grind

theorem selection (f : Prop) (h : ¬newLevy «shimon-bar-yochai» f) : f ∧ newLevy «rabbi-yehudah-b-ilai» f := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold newLevy at *
  grind

end Talmud.ChamberFundingReports
