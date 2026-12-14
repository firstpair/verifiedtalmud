import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:44. Rabbi Jacob bar Aha transmits a distinction between land and movable assets in settling a personal assessment.
MODEL: Compare an available pool of appraisers against the two panel sizes. The ten-person requirement applies only to settlement of an assessment through land in this model.
-/
namespace Talmud.AppraisalResourceQuorum
open Catalog

def test (v : Person) (a l : Prop) (n : Nat) := v=«rabbi-yaakov-b-acha» ∧ (3≤n ∧ (a ∧ l → 10≤n))

theorem criterion (a l : Prop) (n : Nat) :
    test «rabbi-yaakov-b-acha» False l n ∧ ¬test «rabbi-yaakov-b-acha» a l n ↔ a ∧ l ∧ 3≤n ∧ n<10 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbi-yaakov-b-acha» True False n) :
    test «rabbi-yaakov-b-acha» True True (n+k) ↔ 7≤n-3+k := by
  simp [test] at * <;> grind

end Talmud.AppraisalResourceQuorum
