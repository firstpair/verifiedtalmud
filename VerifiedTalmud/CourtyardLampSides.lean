import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 23a:10. Huna states a two-entrance requirement and Rava qualifies it by the sides of the courtyard.
MODEL: Compare the unqualified wording with its refinement, counting lamps only. No disagreement attributed beyond the qualification.
-/
namespace Talmud.CourtyardLampSides
open Catalog

def test (v : Person) (different : Prop) (lamps : Nat) := v=«rav-huna» ∧ 2≤lamps ∨ v=«rava» ∧ 1≤lamps ∧ (different → 2≤lamps)

theorem criterion (d : Prop) (n : Nat) :
    test «rava» d n ∧ ¬test «rav-huna» d n ↔ ¬d ∧ n=1 := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

theorem boundary (d : Prop) (n : Nat) :
    test «rava» d (n+1) ∧ ¬test «rava» d n ↔ (d ∧ n=1) ∨ (¬d ∧ n=0) := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

end Talmud.CourtyardLampSides
