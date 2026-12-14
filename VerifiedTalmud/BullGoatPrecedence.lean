import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:7:3. Rabbi Elazar accepts a sequence with both bull applications before the later goat event.
MODEL: Represent just the narrated chronology by three distinct times. Test its incompatibility with treating the goat event as a prerequisite of the curtain stage. The subsequent challenge is left open.
-/
namespace Talmud.BullGoatPrecedence
open Catalog

def test (v : Person) (b c g : Nat) := v=«rabbi-elazar-b-pedat» ∧ (b<c ∧ c<g)

theorem criterion (b c g : Nat) (h : test «rabbi-elazar-b-pedat» b c g) :
    b+2≤g ∧ ¬(g≤c) := by
  simp [test] at * <;> grind

theorem boundary (b c g k : Nat) (h : test «rabbi-elazar-b-pedat» b c g) :
    test «rabbi-elazar-b-pedat» b (c+k) g ↔ k<g-c := by
  simp [test] at * <;> grind

end Talmud.BullGoatPrecedence
