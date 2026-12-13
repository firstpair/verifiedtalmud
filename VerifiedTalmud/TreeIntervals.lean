import VerifiedTalmud.Catalog

namespace Talmud.TreeIntervals
open Catalog
set_option autoImplicit false

def debate (s h : Prop) := (s ∧ ¬h)

theorem olives (s h : Prop) (x : debate s h) : ∃ a b : Prop, (b ↔ h) ∧ ¬a ∧ ¬b ∧ ¬debate a b := by
  exact ⟨False, False, iff_of_false id x.2, id, id, fun y => y.1⟩

theorem other (s h : Prop) (x : debate s h) : ∃ a b : Prop, (a ↔ s) ∧ a ∧ b ∧ ¬debate a b := by
  exact ⟨True, True, iff_of_true trivial x.1, trivial, trivial, fun y => y.2 trivial⟩

end Talmud.TreeIntervals
