import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 96b:1-2. The alternate report from Rabbi Yehoshua ben Levi treats a split middle leaf as equivalent to removal.
MODEL: Contrast with the first answer’s refusal to infer the split case from actual loss. Compare what each argument establishes, leaving unresolved fitness distinct from positive permission.
-/
namespace Talmud.SplitTwinLeafDefect
open Catalog

def test (v : Person) (u r s : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (r ∨ (u ∧ s))

theorem criterion (r s : Prop) :
    test «rabbi-yehoshua-b-levi» True r s ∧ ¬test «rabbi-yehoshua-b-levi» False r s ↔ ¬r ∧ s := by
  simp [test] at * <;> grind

theorem boundary (u s : Prop) :
    test «rabbi-yehoshua-b-levi» u True s ∧ ¬test «rabbi-yehoshua-b-levi» u False s ↔ ¬u ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.SplitTwinLeafDefect
