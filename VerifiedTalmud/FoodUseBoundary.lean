import VerifiedTalmud.Catalog
/-! 8:1:1–2. Rabbi Mattaniah locates exclusion and inclusion in different classes. Restrict the comparison to human food and animal fodder. -/
namespace Talmud.FoodUseBoundary
open Catalog

inductive Food where | people | fodder deriving DecidableEq
inductive Recipient where | person | animal deriving DecidableEq
def dressing (p : Person) (f : Food) (r : Recipient) :=
  p = «rebbi-mattaniah» ∧ f = .fodder ∧ r = .person
theorem sourceMatters (r : Recipient) :
    (dressing «rebbi-mattaniah» .fodder r ∧ ¬ dressing «rebbi-mattaniah» .people r) ↔ r = .person := by
  simp [dressing]
theorem forWhom (f : Food) :
    (dressing «rebbi-mattaniah» f .person ∧ ¬ dressing «rebbi-mattaniah» f .animal) ↔ f = .fodder := by
  simp [dressing]
theorem unique (f g : Food) (r s : Recipient) (h : dressing «rebbi-mattaniah» f r) (k : dressing «rebbi-mattaniah» g s) :
    f = g ∧ r = s := by
  simp [dressing] at h k; grind

end Talmud.FoodUseBoundary
