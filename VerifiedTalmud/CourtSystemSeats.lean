import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:4:3. Rabbi Yose describes a court of seventy-one, two courts of three, and a court of twenty-three in each town.
MODEL: Count seats rather than distinct incumbents. Keep the three central courts fixed as the number of towns varies.
-/
namespace Talmud.CourtSystemSeats
open Catalog

def test (v : Person) (towns seats : Nat) := v=«rabbi-yose-b-chalafta» ∧ seats=71+3+3+23*towns

theorem criterion (a b x y : Nat) (h : test «rabbi-yose-b-chalafta» a x) (k : test «rabbi-yose-b-chalafta» b y) :
    (x≤y ↔ a≤b) ∧ y-x=23*(b-a) := by
  simp [test] at * <;> grind

theorem boundary (t x : Nat) (h : test «rabbi-yose-b-chalafta» t x) :
    x%23=8 ∧ (71+3+3<23*t ↔ 4≤t) := by
  simp [test] at * <;> grind

end Talmud.CourtSystemSeats
