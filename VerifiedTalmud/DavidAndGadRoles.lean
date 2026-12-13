import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:3:4. The precedent of David going at Gad’s word supplies a king and a prophet in the reconstruction of the original procedure.
MODEL: Track those roles as a joint component of the Temple precedent and aggregate the other proposed requirements separately. No claim that the pair alone completes the procedure.
-/
namespace Talmud.DavidAndGadRoles
open Catalog

def test (v w : Person) (k p r : Prop) := v=«king-david» ∧ w=«gad-the-seer» ∧ (k ∧ p ∧ r)

theorem criterion (k p r : Prop) :
    test «king-david» «gad-the-seer» True True r ∧ ¬test «king-david» «gad-the-seer» k p r ↔ r ∧ (¬k ∨ ¬p) := by
  simp [test,«king-david»,«gad-the-seer»] at * <;> grind

theorem boundary (k p r : Prop) (q : ¬test «king-david» «gad-the-seer» k p r) :
    test «king-david» «gad-the-seer» k p True ↔ k ∧ p ∧ ¬r := by
  simp [test,«king-david»,«gad-the-seer»] at * <;> grind

end Talmud.DavidAndGadRoles
