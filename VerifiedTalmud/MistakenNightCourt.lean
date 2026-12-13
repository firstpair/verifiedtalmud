import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 4:5:2. Rav Shmuel bar Rav Yitzḥak preserves civil judgments rendered at night by mistake.
MODEL: In a file of daytime and mistaken nighttime trials only compare initially proper with effective decisions.
-/
namespace Talmud.MistakenNightCourt
open Catalog

def test (v : Person) (day night proper effective : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ day=proper ∧ day+night=effective

theorem criterion (d n p e : Nat) (h : test «rabbi-shmuel-b-yitzhak» d n p e) :
    e-p=n ∧ (p=e ↔ n=0) := by
  simp [test] at * <;> grind

theorem boundary (d n p e x y : Nat) (h : test «rabbi-shmuel-b-yitzhak» d n p e) (k : test «rabbi-shmuel-b-yitzhak» x y p e) :
    d=x ∧ n=y := by
  simp [test] at * <;> grind

end Talmud.MistakenNightCourt
