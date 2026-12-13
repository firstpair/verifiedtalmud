import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:2:5. Rabbi Abba reports that two survivors may sign with a note that three judged.
MODEL: Separate the original panel count from surviving signatures and test the stated explanatory formula only.
-/
namespace Talmud.SurvivingJudicialSignatures
open Catalog

def test (v : Person) (e : Prop) (j d s : Nat) := v=«rabbi-abba» ∧ (j=3 ∧ d=1 ∧ s+d=j ∧ e)

theorem criterion (e : Prop) (j d s : Nat) (h : test «rabbi-abba» e j d s) :
    s=2 ∧ s<j ∧ e := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) (j d : Nat) :
    test «rabbi-abba» e j d 2 ↔ j=3 ∧ e ∧ d=1 := by
  simp [test] at * <;> grind

end Talmud.SurvivingJudicialSignatures
