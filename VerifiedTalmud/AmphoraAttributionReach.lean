import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:8:8. The opening attribution places the first amphora with Rabbi Yose and the second with both Rabbi Meir and Rabbi Yose.
MODEL: Model the stated distribution before the subsequent challenges. Let f and s indicate whether an explanation must account for the first and second respectively, with at least one required.
-/
namespace Talmud.AmphoraAttributionReach
open Catalog

def test (v : Person) (f s : Prop) := (f ∨ s) ∧ (v=«rabbi-yose-b-chalafta» ∨ (v=«rabbi-meir» ∧ ¬f))

theorem criterion (f s : Prop) :
    test «rabbi-yose-b-chalafta» f s ∧ ¬test «rabbi-meir» f s ↔ f := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (f s : Prop) (q : test «rabbi-meir» f s) :
    test «rabbi-yose-b-chalafta» (¬f) s ∧ ¬test «rabbi-meir» (¬f) s ∧ test «rabbi-yose-b-chalafta» f s := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.AmphoraAttributionReach
