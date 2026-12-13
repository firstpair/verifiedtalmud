import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 13b:12-13. Resh Lakish distinguishes remedy before affliction from the reverse sequence, explaining Rava’s reading.
MODEL: Use strict temporal precedence in the literary argument, with simultaneous events permitted as a test case.
-/
namespace Talmud.RemedyBeforeBlow
open Catalog

def test (v : Person) (israel : Prop) (remedy blow : Nat) := v=«rabbi-shimon-b-lakish» ∧ (israel ∧ remedy<blow ∨ ¬israel ∧ blow<remedy)

theorem criterion (r b : Nat) :
    (test «rabbi-shimon-b-lakish» True r b ∨ test «rabbi-shimon-b-lakish» False r b) ↔ r≠b := by
  simp [test] at * <;> grind

theorem boundary (r b k : Nat) (_h : test «rabbi-shimon-b-lakish» True r b) :
    test «rabbi-shimon-b-lakish» False (r+k) b ↔ b-r<k := by
  simp [test] at * <;> grind

end Talmud.RemedyBeforeBlow
