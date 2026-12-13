import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:3:5. Rabbi Halaphta ben Shaul’s age distinction follows a reconciliation by dependence on the father.
MODEL: Count independent adults a, dependent adults b, independent minors c and dependent minors d. Compare numbers answering directly to the fellowship if adulthood governs or if independence governs. Do not assume age always tracks dependency.
-/
namespace Talmud.DependentHouseholdTest
open Catalog

def test (v : Person) (a b c d x y : Nat) := v=«rebbi-halaphta-b-shal» ∧ (x=a+b ∧ y=a+c ∧ x≤a+b+c+d ∧ y≤a+b+c+d)

theorem criterion (a b c d x y : Nat) (q : test «rebbi-halaphta-b-shal» a b c d x y) :
    (x=y ↔ b=c) ∧ (x<y ↔ b<c) := by
  simp [test] at * <;> grind

theorem boundary (a b c d x y : Nat) (q : test «rebbi-halaphta-b-shal» a b c d x y) (h : 0<c) :
    test «rebbi-halaphta-b-shal» (a+1) b (c-1) d (x+1) y ∧ ¬test «rebbi-halaphta-b-shal» (a+1) b (c-1) d x y := by
  simp [test] at * <;> grind

end Talmud.DependentHouseholdTest
