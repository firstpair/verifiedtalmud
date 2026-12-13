import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 51a:7-8. Rav Ashi selects self-assessment over a handhold to explain the kid’s case.
MODEL: Compare explanatory coverage only. Counts record jumps with handholds only, assessment only and both.
-/
namespace Talmud.SkylightExplanations
open Catalog

def test (v : Person) (grip judgment both explained : Nat) := v=«rav-ashi» ∧ explained=judgment+both ∧ grip+judgment+both≥explained

theorem criterion (g j b e : Nat) (h : test «rav-ashi» g j b e) :
    g+b<e ↔ g<j := by
  simp [test] at * <;> grind

theorem boundary (g j b e : Nat) (h : test «rav-ashi» g j b e) :
    (e=g+j+b ∧ g+b<e) ↔ g=0 ∧ j>0 := by
  simp [test] at * <;> grind

end Talmud.SkylightExplanations
