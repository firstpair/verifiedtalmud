import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 149b:2. Rav Yehuda transmits Rav’s household illustration of the burden of interest.
MODEL: For a teaching exercise compare principal p and repayment r. Test only this educational rationale, with h for family and e for pedagogic intent. No inference to ordinary lending.
-/
namespace Talmud.HouseholdInterestIllustration
open Catalog

def test (v w : Person) (h e : Prop) (p r : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (h ∧ e ∧ p<r)

theorem criterion (h e : Prop) (p r k : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» h e p r) :
    test «rav-yehudah-b-yechezkel» «rav» h e (p+k) r ↔ k<r-p := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

theorem boundary (h e : Prop) (p r x y : Nat) (q : test «rav-yehudah-b-yechezkel» «rav» h e p r) (t : test «rav-yehudah-b-yechezkel» «rav» h e x y) :
    test «rav-yehudah-b-yechezkel» «rav» h e (p+x) (r+y) ∧ (r+y)-(p+x)=(r-p)+(y-x) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> grind

end Talmud.HouseholdInterestIllustration
