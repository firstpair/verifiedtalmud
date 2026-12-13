import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 22b:23. Rabbi Yishmael and the Rabbis distinguish how many sides of a verbal analogy are free.
MODEL: Compare derivations that survive an objection, restricting the side count to zero, one or two. The first flag selects Rabbi Yishmael and the other reading is collective.
-/
namespace Talmud.FreeAnalogyObjection
open Catalog

def test (v : Person) (b o : Prop) (x : Nat) := v=«rabbi-yishmael-b-elisha» ∧ (x≤2 ∧ 0<x ∧ (o → b ∨ x=2))

theorem criterion (o : Prop) (x : Nat) :
    test «rabbi-yishmael-b-elisha» True o x ∧ ¬test «rabbi-yishmael-b-elisha» False o x ↔ o ∧ x=1 := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) (x : Nat) :
    test «rabbi-yishmael-b-elisha» b False x ∧ test «rabbi-yishmael-b-elisha» b True x ↔ x=2 ∨ b ∧ x=1 := by
  simp [test] at * <;> grind

end Talmud.FreeAnalogyObjection
