import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 54a:14. Rabbi Yose associates the first mule with the close of the first Shabbat. Rabban Shimon ben Gamliel places it in Anah’s time.
MODEL: Measure elapsed time from the close of the first Shabbat. Model sightings by the earliest possible observation on each reading, assuming continued existence thereafter.
-/
namespace Talmud.MuleOriginChronology
open Catalog

def test (v : Person) (anah observed : Nat) := v=«rabbi-yose-b-chalafta» ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ anah≤observed

theorem criterion (a o : Nat) :
    test «rabbi-yose-b-chalafta» a o ∧ ¬test «rabban-shimon-b-gamliel-(ii)» a o ↔ o<a := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (a o j : Nat) (_k : ¬test «rabban-shimon-b-gamliel-(ii)» a o) :
    test «rabban-shimon-b-gamliel-(ii)» a (o+j) ↔ a-o≤j := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.MuleOriginChronology
