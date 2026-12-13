import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:3:6. Rabbi Yehuda reads the contract as ending a husband’s offering obligations on divorce.
MODEL: Count currently charged offerings among n outstanding obligations of the wife. Let d mean divorce with the stated release. No cancellation of her own obligation is implied.
-/
namespace Talmud.DivorceOfferingRelease
open Catalog

def test (v : Person) (d : Prop) (n x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ ((d → x=0) ∧ (¬d → x=n))

theorem criterion (n x : Nat) (q : test «rabbi-yehudah-b-ilai» False n x) :
    test «rabbi-yehudah-b-ilai» True n x ↔ n=0 := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (n x m y : Nat) (q : test «rabbi-yehudah-b-ilai» d n x) (k : test «rabbi-yehudah-b-ilai» d m y) :
    test «rabbi-yehudah-b-ilai» d (n+m) (x+y) ∧ (x<y → n<m ∧ ¬d) := by
  by_cases e : d <;> simp [test, e] at * <;> grind

end Talmud.DivorceOfferingRelease
