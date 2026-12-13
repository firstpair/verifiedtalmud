import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 61a:12-13. The first view makes wife and children an exception. Rabbi Yehuda denies that exception for the priest.
MODEL: Compare only these two positions in the specified marriage case. Encode denial of permission in the wife-and-children case.
-/
namespace Talmud.PriestCondition
open Catalog

def test (v : Person) (wife children permitted : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((wife ∧ children) → ¬permitted)

theorem conflict (w c : Prop) :
    ¬test «rabbi-yehudah-b-ilai» w c (w ∧ c) ↔ w ∧ c := by
  simp [test] at * <;> grind

theorem unanimity (w c p : Prop) (h : test «rabbi-yehudah-b-ilai» w c p) (k : p → w ∧ c) :
    ¬p := by
  simp [test] at * <;> grind

end Talmud.PriestCondition
