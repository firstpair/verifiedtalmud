import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 9:1:13. Rabbi Shimon ben Yohai reasons from the bird to a human being.
MODEL: Represent the generalization from the observed bird by a premise excluding a fate independent of heaven, then the comparison by transfer of that exclusion. Do not infer guaranteed safety.
-/
namespace Talmud.SparrowInference
open Catalog

def test (v : Person) (b h t : Prop) := v=«shimon-bar-yochai» ∧ (¬b ∧ (t → (¬b → ¬h)))

theorem criterion (h t : Prop) :
    test «shimon-bar-yochai» False h t ∧ test «shimon-bar-yochai» False (¬h) t ↔ ¬t := by
  simp [test] at * <;> grind

theorem boundary (b h t : Prop) (q : test «shimon-bar-yochai» b h t) (k : h) :
    ¬t ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.SparrowInference
