import VerifiedTalmud.Catalog
/-! 29a:20–21. RECONCILIATION Assign the two statements to different forms of dedication of a firstborn. -/
namespace Talmud.MandateAndBan
open Catalog

inductive Kind where | value | altar deriving DecidableEq
def resolves (p : Person) (permitted : Kind → Bool) :=
  p = «rabbi-yishmael-b-elisha» ∧ permitted .value = true ∧ permitted .altar = false

theorem separate (f : Kind → Bool) (h : resolves «rabbi-yishmael-b-elisha» f) : f .value ≠ f .altar := by
  rw [h.2.1,h.2.2]; decide

theorem unique (f g : Kind → Bool) (h : resolves «rabbi-yishmael-b-elisha» f) (k : resolves «rabbi-yishmael-b-elisha» g) : f = g := by
  funext t
  cases t
  · exact h.2.1.trans k.2.1.symm
  · exact h.2.2.trans k.2.2.symm

end Talmud.MandateAndBan
