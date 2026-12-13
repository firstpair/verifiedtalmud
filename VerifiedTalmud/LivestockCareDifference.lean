import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:4:2. Rabbi Yose extends the care period to three months in the small livestock reading.
MODEL: Adopt the bracketed small stock reading followed by the English. Compare to thirty days before local modifications, with each lunar month assumed twenty-nine or thirty days.
-/
namespace Talmud.LivestockCareDifference
open Catalog

def test (v : Person) (a b c t : Nat) := v=«rabbi-yose-b-chalafta» ∧ (29≤a ∧ a≤30 ∧ 29≤b ∧ b≤30 ∧ 29≤c ∧ c≤30 ∧ t=a+b+c)

theorem criterion (a b c t : Nat) (h : test «rabbi-yose-b-chalafta» a b c t) :
    57≤t-30 ∧ t-30≤60 := by
  simp [test] at * <;> grind

theorem boundary (a b c t : Nat) (h : test «rabbi-yose-b-chalafta» a b c t) :
    t-30=60 ↔ a=30 ∧ b=30 ∧ c=30 := by
  simp [test] at * <;> grind

end Talmud.LivestockCareDifference
