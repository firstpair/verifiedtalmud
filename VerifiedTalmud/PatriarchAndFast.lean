import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 2:1:6. Ḥelbo asks the patriarch to join. The following inference makes absence of the patriarch an objection to these fasts.
MODEL: Count otherwise eligible fasts failing only this proposed attendance test. Do not identify the patriarch beyond his title.
-/
namespace Talmud.PatriarchAndFast
open Catalog

def test (v : Person) (total attended deficient : Nat) := v=«rabbi-helbo» ∧ attended+deficient=total

theorem criterion (t a d : Nat) (h : test «rabbi-helbo» t a d) :
    d=t ↔ a=0 := by
  simp [test] at * <;> grind

theorem boundary (t a d k : Nat) (h : test «rabbi-helbo» t a d) :
    test «rabbi-helbo» t (a+k) (d-k) ↔ k≤d := by
  simp [test] at * <;> grind

end Talmud.PatriarchAndFast
