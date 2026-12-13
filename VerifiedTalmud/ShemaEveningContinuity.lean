import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63b:11. Rabbi Tanhum of Kefar Akko stresses the effect of missing a single evening despite a lifetime of recitation.
MODEL: Model the unbroken sequence, not a legal erasure of earlier readings. Count one morning and evening per day.
-/
namespace Talmud.ShemaEveningContinuity
open Catalog

def test (v : Person) (d m e : Nat) := v=«rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» ∧ (m≤d ∧ e≤d ∧ m+e=2*d)

theorem criterion (d m e : Nat) :
    test «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» d m e ↔ m=d ∧ e=d := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) (h : 0<d) :
    ¬test «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» d d (d-1) ∧ ¬test «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» d (d+1) (d-1) ∧ d+1+(d-1)=2*d := by
  simp [test] at * <;> grind

end Talmud.ShemaEveningContinuity
