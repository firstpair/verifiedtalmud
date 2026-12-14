import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 31b:9-11. Rabbi Elazar objects to spending the whole debt on distant litigation.
MODEL: Assume full recovery and compare local cost l against travel cost t for debt d. Net value is truncated at zero.
-/
namespace Talmud.CourtTravelNetRecovery
open Catalog

def test (v : Person) (d l t : Nat) := v=«rabbi-elazar-b-pedat» ∧ (d-t<d-l)

theorem criterion (d l t : Nat) :
    test «rabbi-elazar-b-pedat» d l t ↔ l<min d t := by
  simp [test] at * <;> grind

theorem boundary (d l : Nat) (p : l<d) :
    test «rabbi-elazar-b-pedat» d l d ∧ (∀ t : Nat, d≤t → d-t=0 ∧ test «rabbi-elazar-b-pedat» d l t) := by
  simp [test] at * <;> grind

end Talmud.CourtTravelNetRecovery
