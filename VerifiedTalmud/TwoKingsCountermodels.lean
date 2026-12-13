import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 17a:3-7. Zedekiah and Jehoiakim serve as opposite counterexamples to a proposed moral reading of the dispute. The answer shifts to harshness and gentleness.
MODEL: Compare only implications about goodness of ruler and generation. No assignment to the two original disputants.
-/
namespace Talmud.TwoKingsCountermodels
open Catalog

def test (v : Person) (rulerFirst : Prop) := ∀ goodLeader goodGeneration : Prop, ((v=«zedekiah» ∧ goodLeader ∧ ¬goodGeneration) ∨ (v=«jehoiakim» ∧ ¬goodLeader ∧ goodGeneration)) → (rulerFirst ∧ goodLeader → goodGeneration) ∧ (¬rulerFirst ∧ goodGeneration → goodLeader)

theorem criterion (r : Prop) :
    test «zedekiah» r ↔ ¬r := by
  constructor
  · intro h
    have k := h True False (by simp)
    grind
  · simp [test,«zedekiah»,«jehoiakim»] <;> grind

theorem boundary (r : Prop) :
    test «jehoiakim» r ↔ r := by
  constructor
  · intro h
    have k := h False True (by simp)
    grind
  · simp [test,«zedekiah»,«jehoiakim»] <;> grind

end Talmud.TwoKingsCountermodels
