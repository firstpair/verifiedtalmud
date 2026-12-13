import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63a:10. Hillel the Elder advises disseminating when others gather in and when a generation loves Torah.
MODEL: Treat these as two alternative signals and check their consistency without prescribing a tie-breaker. The first flag denotes others gathering in.
-/
namespace Talmud.HillelTeachingSignals
open Catalog

def test (v : Person) (g l d : Prop) := v=«hillel» ∧ ((d ↔ g) ∧ (d ↔ l))

theorem criterion (g l : Prop) :
    test «hillel» g l True ∨ test «hillel» g l False ↔ (g ↔ l) := by
  simp [test] at * <;> grind

theorem boundary (g l d : Prop) (q : test «hillel» g l d) :
    ¬test «hillel» (¬g) l (¬d) ∧ test «hillel» (¬g) (¬l) (¬d) := by
  simp [test] at * <;> grind

end Talmud.HillelTeachingSignals
