import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 36b:19-20. Rabbi explicitly retracts the earlier day-one answer in favor of Rabbi Ḥiyya’s nine years and one day.
MODEL: Model the two reports before retraction. Supply the latter anniversary as a date, avoiding calendar assumptions.
-/
namespace Talmud.RevisedThreshold
open Catalog

def test (v : Person) (anniversary age : Nat) := (if v=«rabi» then 1 else anniversary)≤age

theorem change (a n : Nat) :
    (test «rabi» a n ∧ ¬test «rabbi-chiyya» a n) ↔ 1≤n ∧ n<a := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> omega

theorem stable (a n x : Nat) (h : 1≤a) (k : test «rabbi-chiyya» a n) :
    test «rabi» a (n+x) ∧ test «rabbi-chiyya» a (n+x) := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> omega

end Talmud.RevisedThreshold
