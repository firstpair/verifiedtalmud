import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 126a:10-11. Rava explains two differences between Rabbi Meir and Rabbi Yose in the threshold case.
MODEL: Model sufficient neck space, sufficient cavity adjacent to the source and inward position separately. Compare these proposed grounds only.
-/
namespace Talmud.LintelCavityDistinction
open Catalog

def test (v : Person) (n c i : Prop) := v=«rabbi-meir» ∧ n ∨ v=«rabbi-yose-b-chalafta» ∧ c ∧ i

theorem criterion (n c : Prop) :
    ((test «rabbi-meir» n c False ↔ test «rabbi-yose-b-chalafta» n c False) ∧ (test «rabbi-meir» n c True ↔ test «rabbi-yose-b-chalafta» n c True)) ↔ ¬n ∧ ¬c := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n c i : Prop) (k : ¬test «rabbi-yose-b-chalafta» n c i) :
    test «rabbi-yose-b-chalafta» n c (¬i) ↔ c := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.LintelCavityDistinction
