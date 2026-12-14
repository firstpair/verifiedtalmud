import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 23a:8-9. Rav Amram challenges a blanket blessing rule and Abaye distinguishes uncertain obligations.
MODEL: Test compatibility with circumstances in which blessing is impossible. The first rule is the blanket premise under attack. Include the answer’s festival exception for avoiding contempt.
-/
namespace Talmud.DemaiBlessingCounterexample
open Catalog

def test (v : Person) (d p c : Prop) := (v=«rav-amram» ∧ p) ∨ (v=«abaye» ∧ (d ∨ c → p))

theorem criterion (d c p : Prop) :
    test «abaye» d p c ∧ ¬test «rav-amram» d p c ↔ ¬p ∧ ¬d ∧ ¬c := by
  simp [test,«rav-amram»,«abaye»] at * <;> grind

theorem boundary (d p : Prop) :
    test «abaye» d p False ∧ ¬test «abaye» d p True ↔ ¬d ∧ ¬p := by
  simp [test,«rav-amram»,«abaye»] at * <;> grind

end Talmud.DemaiBlessingCounterexample
