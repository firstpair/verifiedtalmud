import VerifiedTalmud.Catalog

namespace Talmud.WarningEvidence
open Catalog
set_option autoImplicit false

def supported (p : Person) (warning later : Nat) (self : Prop) :=
  2 ≤ warning ∧ (2 ≤ later ∨ (p = «rabbi-eliezer-b-hyrcanus» ∧ (1 ≤ later ∨ self)))

theorem gap (w n : Nat) (s : Prop) :
    supported «rabbi-eliezer-b-hyrcanus» w n s ∧ ¬supported «rabbi-yehoshua-b-hananyah» w n s ↔
    2 ≤ w ∧ (n=1 ∨ (n=0 ∧ s)) := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold supported
  grind

theorem witnessBudget (w n : Nat) (s : Prop) (h : supported «rabbi-yehoshua-b-hananyah» w n s) :
    4 ≤ w+n ∧ (w+n=4 ↔ w=2 ∧ n=2) := by
  have d : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold supported at h
  grind

end Talmud.WarningEvidence
