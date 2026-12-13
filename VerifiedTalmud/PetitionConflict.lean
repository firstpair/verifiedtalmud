import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 3:10:3. Rabbi Zeira appears in a chain interpreting a conflicting petition as prevailing in this case.
MODEL: Model just the contrast between initial decree and petition in a binary outcome. Do not select an ultimate authority among the alternative reports or infer a general law of prayer.
-/
namespace Talmud.PetitionConflict
open Catalog

def test (v : Person) (d p i : Prop) := v=«rav-zera» ∧ (((¬(d ↔ p)) → ((i ↔ p) ∧ ¬(i ↔ d))))

theorem criterion (d p i : Prop) :
    (test «rav-zera» d p i ∧ ¬test «rav-zera» p d i) ↔ ¬(d ↔ p) ∧ (i ↔ p) := by
  simp [test] at * <;> grind

theorem boundary (d p i : Prop) :
    (test «rav-zera» d p i ∧ test «rav-zera» d p (¬i)) ↔ (d ↔ p) := by
  simp [test] at * <;> grind

end Talmud.PetitionConflict
