import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:2:9. Rabbi Hila distinguishes changes in valuation and the text retains the lower original redemption rate after appreciation.
MODEL: Use the example of one hundred rising to two hundred per remaining year. Compare the two totals for whole remaining years without extending the calculation to a different contractual term.
-/
namespace Talmud.RedemptionAppreciation
open Catalog

def test (v : Person) (n x y : Nat) := v=«rabbi-ila-jerusalem» ∧ (x=100*n ∧ y=200*n)

theorem criterion (n x y : Nat) (q : test «rabbi-ila-jerusalem» n x y) :
    y-x=x ∧ (x<y ↔ 0<n) := by
  simp [test] at * <;> grind

theorem boundary (n x y k r s : Nat) (p : test «rabbi-ila-jerusalem» n x y) (q : test «rabbi-ila-jerusalem» k r s) (h : k≤n) :
    test «rabbi-ila-jerusalem» (n-k) (x-r) (y-s) ∧ (x-r)+(y-s)=300*(n-k) := by
  simp [test] at * <;> omega

end Talmud.RedemptionAppreciation
