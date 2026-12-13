import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 16b:10. Rava asks whether the duration required for the offering also applies to the other sanction.
MODEL: Hold the warning and other prerequisites fixed. Let t be a positive threshold and d elapsed time. A flag selects extension of the duration requirement. The question remains open.
-/
namespace Talmud.TarryingQuestionInterval
open Catalog

def test (v : Person) (e : Prop) (t d : Nat) := v=«rava» ∧ (0<t ∧ (e → t≤d))

theorem criterion (t d : Nat) :
    test «rava» False t d ∧ ¬test «rava» True t d ↔ d<t := by
  simp [test] at * <;> grind

theorem boundary (t d k : Nat) (q : test «rava» False t d) (p : ¬test «rava» True t d) :
    test «rava» True t (d+k) ↔ 0<t-d ∧ t-d≤k := by
  simp [test] at * <;> omega

end Talmud.TarryingQuestionInterval
