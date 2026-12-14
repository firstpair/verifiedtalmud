import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99b:13. Rabbi Abbahu distinguishes credit to Moses from performance by Aaron.
MODEL: Use two possible performers with exactly one actual agent. Model credit to Moses either by performance or by causing Aaron to act.
-/
namespace Talmud.CreditedRiverAction
open Catalog

def test (v w z : Person) (m a c : Prop) := v=«rabbi-abahu» ∧ w=«moses» ∧ z=«aaron» ∧ (m ↔ ¬a) ∧ (m ∨ c ∧ a)

theorem criterion (m a c : Prop) (h : test «rabbi-abahu» «moses» «aaron» m a c) (k : a) :
    ¬m ∧ c := by
  simp [test,«rabbi-abahu»,«moses»,«aaron»] at * <;> grind

theorem boundary (m a c : Prop) (h : test «rabbi-abahu» «moses» «aaron» m a c) :
    test «rabbi-abahu» «moses» «aaron» m a (¬c) ↔ m := by
  simp [test,«rabbi-abahu»,«moses»,«aaron»] at * <;> grind

end Talmud.CreditedRiverAction
