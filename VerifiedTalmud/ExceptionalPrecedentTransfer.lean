import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:3. Resh Lakish explains Rabbi Meir’s inference from two consequences for a false accuser. The Sages challenge generalization from an exception.
MODEL: Separate the precedent from the transfer premise and leave other sanctions outside the model.
-/
namespace Talmud.ExceptionalPrecedentTransfer
open Catalog

def test (v w : Person) (p t c : Prop) := v=«rabbi-meir» ∧ w=«rabbi-shimon-b-lakish» ∧ (p ∧ t → c)

theorem criterion (p t c : Prop) (h : test «rabbi-meir» «rabbi-shimon-b-lakish» p t c) (q : p ∧ ¬c) :
    ¬t := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (p t : Prop) :
    test «rabbi-meir» «rabbi-shimon-b-lakish» p t True ∧ ¬test «rabbi-meir» «rabbi-shimon-b-lakish» p t False ↔ p ∧ t := by
  simp [test,«rabbi-meir»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ExceptionalPrecedentTransfer
