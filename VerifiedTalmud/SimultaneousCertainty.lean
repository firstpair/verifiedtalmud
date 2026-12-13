import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 91a:3-6. The discussion tests Rabbi Yehuda’s reported liability against a reading that rejects uncertain warning, then invokes an alternate transmission.
MODEL: Model compatibility of the reported result with prior certainty or acceptance of doubtful warning. The combined case in the analogy supplies certainty, while separate events may not.
-/
namespace Talmud.SimultaneousCertainty
open Catalog

def test (v : Person) (known together accepts : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (known ∨ together ∨ accepts)

theorem criterion (k a : Prop) :
    test «rabbi-yehudah-b-ilai» k True a ∧ ¬test «rabbi-yehudah-b-ilai» k False a ↔ ¬k ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (t a : Prop) :
    (∀ k : Prop, test «rabbi-yehudah-b-ilai» k t a → k) ↔ ¬t ∧ ¬a := by
  constructor
  · intro h
    have q := h False
    simp [test] at q <;> grind
  · intro h k p
    simp [test] at p <;> grind

end Talmud.SimultaneousCertainty
