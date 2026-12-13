import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 30b:4-7. Rabbi Judah’s reports are reconciled by retained attention after evening immersion.
MODEL: Require earlier immersion and sunset for both morning cases, then distinguish a renewed immersion after lapse of attention. Model the answer at this stage only.
-/
namespace Talmud.EveningImmersionAttention
open Catalog

def test (v : Person) (e s l r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (e ∧ s ∧ (l ↔ r))

theorem criterion (e s l r : Prop) (h : test «rabbi-yehudah-b-ilai» e s l r) :
    test «rabbi-yehudah-b-ilai» e s (¬l) (¬r) ∧ ¬test «rabbi-yehudah-b-ilai» e s (¬l) r := by
  simp [test] at * <;> grind

theorem boundary (e s l r : Prop) (q : ¬test «rabbi-yehudah-b-ilai» e s l r) :
    test «rabbi-yehudah-b-ilai» e s l (¬r) ↔ e ∧ s := by
  simp [test] at * <;> grind

end Talmud.EveningImmersionAttention
