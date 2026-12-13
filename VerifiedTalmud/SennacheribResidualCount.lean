import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 95b:5. Rav Yehuda transmits Rav’s enumeration of three groups in Sennacherib’s company before an unnamed remainder.
MODEL: Assume the listed groups of forty-five, eighty and sixty thousand are disjoint. Count only these and the unspecified residual group. The total is a variable rather than a historical assertion.
-/
namespace Talmud.SennacheribResidualCount
open Catalog

def test (v w : Person) (n t : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (45000+80000+60000+n=t)

theorem criterion (n t : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» n t) :
    185000≤t ∧ t-185000=n ∧ (0<n ↔ 185000<t) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

theorem boundary (n t : Nat) (h : test «rav-yehudah-b-yechezkel» «rav» n t) :
    (2*n>t ↔ 370000<t) ∧ (2*n=t ↔ n=185000) := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

end Talmud.SennacheribResidualCount
