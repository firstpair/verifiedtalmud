import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 65b:8. Rabbi Eliezer treats the attached hive as land for a prosbul.
MODEL: Test the land condition only, assuming independently qualifying parcels or attached hives. No inference about other movable goods.
-/
namespace Talmud.HiveLandRoute
open Catalog

def test (v : Person) (plots hives : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ 0<plots+hives

theorem difference (p h : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» p h ∧ ¬test «rabbi-eliezer-b-hyrcanus» p 0) ↔ p=0 ∧ h>0 := by
  simp [test] at * <;> omega

theorem disposal (p h k : Nat)  :
    ¬test «rabbi-eliezer-b-hyrcanus» p (h-k) ↔ p=0 ∧ h≤k := by
  simp [test] at * <;> omega

end Talmud.HiveLandRoute
