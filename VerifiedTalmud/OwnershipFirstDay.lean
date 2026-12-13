import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 135b:9-12. Rabbi Yirmeya’s proposed case depends on how limited ownership is treated and Rav Mesharshiya supplies another case.
MODEL: Compare availability of the examples, not ultimate law. Let f denote a purchase limited to future produce, e its equation to ownership of the body and c a condition against immersion.
-/
namespace Talmud.OwnershipFirstDay
open Catalog

def test (v : Person) (f e c : Prop) := v=«rabbi-yirmeyah» ∧ f ∧ ¬e ∨ v=«rav-mesharshiya» ∧ c

theorem criterion (f c : Prop) :
    (test «rabbi-yirmeyah» f True c ∨ test «rav-mesharshiya» f True c) ↔ c := by
  simp [test,«rabbi-yirmeyah»,«rav-mesharshiya»] at * <;> grind

theorem boundary (f c : Prop) :
    (test «rabbi-yirmeyah» f False c ∨ test «rav-mesharshiya» f False c) ∧ ¬(test «rabbi-yirmeyah» f True c ∨ test «rav-mesharshiya» f True c) ↔ f ∧ ¬c := by
  simp [test,«rabbi-yirmeyah»,«rav-mesharshiya»] at * <;> grind

end Talmud.OwnershipFirstDay
