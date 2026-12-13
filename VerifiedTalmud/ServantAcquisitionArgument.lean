import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 105a:4. Resh Lakish invokes Nebuchadnezzar’s status as servant to answer a claim of transferred ownership.
MODEL: Treat the analogy as an implication about title retained through acquisition by a servant, not a historical property rule.
-/
namespace Talmud.ServantAcquisitionArgument
open Catalog

def test (v w : Person) (s a p : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«nebuchadnezzar» ∧ (s ∧ a → p)

theorem criterion (s a p : Prop) (h : test «rabbi-shimon-b-lakish» «nebuchadnezzar» s a p) (q : a ∧ ¬p) :
    ¬s := by
  simp [test,«rabbi-shimon-b-lakish»,«nebuchadnezzar»] at * <;> grind

theorem boundary (s a : Prop) :
    test «rabbi-shimon-b-lakish» «nebuchadnezzar» s a True ∧ ¬test «rabbi-shimon-b-lakish» «nebuchadnezzar» s a False ↔ s ∧ a := by
  simp [test,«rabbi-shimon-b-lakish»,«nebuchadnezzar»] at * <;> grind

end Talmud.ServantAcquisitionArgument
