import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 47a:1. Rava distinguishes two known adjacent cysts from one appearing divided, with communication resolving the latter.
MODEL: Track only when the apparent pair is accepted as one. No practical inspection advice.
-/
namespace Talmud.ApparentPair
open Catalog

def test (v : Person) (knownPair communicates : Prop) := v=«rava» ∧ ¬knownPair ∧ communicates

theorem ambiguity (k c : Prop) :
    (¬test «rava» k c ∧ ¬k) ↔ ¬k ∧ ¬c := by
  simp [test] at * <;> grind

theorem diagnostic (k : Prop) :
    (test «rava» k True ↔ test «rava» k False) ↔ k := by
  simp [test] at * <;> grind

end Talmud.ApparentPair
