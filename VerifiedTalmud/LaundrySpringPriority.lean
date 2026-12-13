import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 11:1:6. Rabbi Yoḥanan identifies Rabbi Yose as treating laundry as a necessity. Local laundry takes precedence over outsiders’ lives and the latter over local beasts.
MODEL: Use strict priority ranks only for these three conflicting claims, with lower ranks served first. Do not transfer this priority to personal bathing.
-/
namespace Talmud.LaundrySpringPriority
open Catalog

def test (v : Person) (laundry outside beasts : Nat) := v=«rabbi-yose-b-chalafta» ∧ laundry<outside ∧ outside<beasts

theorem criterion (l o b : Nat) (h : test «rabbi-yose-b-chalafta» l o b) :
    l+2≤b ∧ (b=l+2 → o=l+1) := by
  simp [test] at * <;> grind

theorem boundary (l b : Nat) :
    (∃ o, test «rabbi-yose-b-chalafta» l o b) ↔ l+2≤b := by
  constructor
  · rintro ⟨o,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨l+1,by simp [test] <;> omega⟩

end Talmud.LaundrySpringPriority
