import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:7:5. Rabbi Elazar counts the ruined town before the two thousand cubits and Samuel measures from the eruv.
MODEL: Measure one ray from the deposit with b cubits to the edge and t total cubits traveled.
-/
namespace Talmud.RuinedTownAllowance
open Catalog

def test (v : Person) (b t : Nat) := v=«rabbi-elazar-b-pedat» ∧ t≤b+2000 ∨ v=«shmuel-(amora)» ∧ t≤2000

theorem criterion (b t : Nat) :
    test «rabbi-elazar-b-pedat» b t ∧ ¬test «shmuel-(amora)» b t ↔ 0<t-2000 ∧ t-2000≤b := by
  simp [test,«rabbi-elazar-b-pedat»,«shmuel-(amora)»] at * <;> grind

theorem boundary (b t : Nat) (h : test «rabbi-elazar-b-pedat» b t) (k : ¬test «shmuel-(amora)» b t) :
    b+2000-t+(t-2000)=b := by
  simp [test,«rabbi-elazar-b-pedat»,«shmuel-(amora)»] at * <;> grind

end Talmud.RuinedTownAllowance
