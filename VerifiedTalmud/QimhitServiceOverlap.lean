import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 1:1:23. Qimhit saw Simeon and his brother officiate in succession on a single day.
MODEL: Count the seven sons as distinct officeholders. Let k others besides that pair also serve on the reported day and count the sons needing another day of service.
-/
namespace Talmud.QimhitServiceOverlap
open Catalog

def test (v w : Person) (k n : Nat) := v=«kimchit» ∧ w=«simeon-b-qimhit» ∧ (k≤5 ∧ n+k+2=7)

theorem criterion (k n : Nat) (h : test «kimchit» «simeon-b-qimhit» k n) :
    n≤5 ∧ (n=5 ↔ k=0) := by
  simp [test,«kimchit»,«simeon-b-qimhit»] at * <;> grind

theorem boundary (k n : Nat) (h : test «kimchit» «simeon-b-qimhit» k n) :
    (n<k+2 ↔ k≥2) ∧ n≠k+2 := by
  simp [test,«kimchit»,«simeon-b-qimhit»] at * <;> grind

end Talmud.QimhitServiceOverlap
