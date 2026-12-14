import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:17. The objection to the worker from Akhbar’s lamp is answered by his dependence on it for attendance.
MODEL: Compare a direct service requirement with counting the service enabled by travel. Let attendance with and without the lamp be independent inputs, not an assumption about all workers.
-/
namespace Talmud.AkhbarLampBenefit
open Catalog

def test (v : Person) (d t n : Prop) := v=«rebbi-hanania-from-akhbar» ∧ (d ∨ t ∧ ¬n)

theorem criterion (d t n : Prop) :
    test «rebbi-hanania-from-akhbar» d t n ∧ ¬d ↔ ¬d ∧ t ∧ ¬n := by
  simp [test] at * <;> grind

theorem boundary (d t n : Prop) (h : test «rebbi-hanania-from-akhbar» d t n) :
    test «rebbi-hanania-from-akhbar» d n t ↔ d := by
  simp [test] at * <;> grind

end Talmud.AkhbarLampBenefit
