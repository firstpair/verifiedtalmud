import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 107b:5. Gehazi answers Elisha’s appeal to return with a received statement about sin and leading others astray.
MODEL: Test the logical reach of the reply as a conditional about opportunity. Keep the command, opportunity and actual return distinct.
-/
namespace Talmud.GehaziReplyLogic
open Catalog

def test (v w : Person) (s m o : Prop) := v=«elisha» ∧ w=«gechazi» ∧ ((s ∧ m → ¬o))

theorem criterion (s m o : Prop) (h : test «elisha» «gechazi» s m o) (q : o) :
    (s → ¬m) ∧ (m → ¬s) := by
  simp [test,«elisha»,«gechazi»] at * <;> grind

theorem boundary (s m : Prop) :
    test «elisha» «gechazi» s m False ∧ ¬test «elisha» «gechazi» s m True ↔ s ∧ m := by
  simp [test,«elisha»,«gechazi»] at * <;> grind

end Talmud.GehaziReplyLogic
