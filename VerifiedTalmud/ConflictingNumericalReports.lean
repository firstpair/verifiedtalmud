import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 82b:7-8. Rav Nahman’s report from Rav gives 424 where the baraita gives 60.
MODEL: Treat the two transmitted totals as distinct numerical readings of one count. Test how far a proposed common reconstruction x would have to depart from either numeral. No textual adjustment is proposed.
-/
namespace Talmud.ConflictingNumericalReports
open Catalog

def test (v w : Person) (x k : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ (424≤x+k ∧ x≤424+k ∧ 60≤x+k ∧ x≤60+k)

theorem criterion (x k : Nat) (h : test «rav-nachman-b-yaakov» «rav» x k) :
    182≤k ∧ (k=182 → x=242) := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> omega

theorem boundary (k : Nat) :
    test «rav-nachman-b-yaakov» «rav» 242 k ↔ 182≤k := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> omega

end Talmud.ConflictingNumericalReports
