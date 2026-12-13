import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 7b:21-26. The schools distinguish night from a Sabbath daytime when an individual offering cannot be brought.
MODEL: Fix day eighty-one and separate suitability for an individual from suitability for the public. Compare the proposed individual criterion with the broader reply. Do not identify either school with an individual.
-/
namespace Talmud.EightyFirstDayDistinction
open Catalog

def test (i p : Prop) := i ∨ p

theorem criterion (i p : Prop) :
    test i p ∧ ¬i ↔ p ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i p q : Prop) (h : test i p) (k : ¬test i q) :
    ¬i ∧ p ∧ ¬q ∧ ¬(p ↔ q) := by
  simp [test] at * <;> grind

end Talmud.EightyFirstDayDistinction
