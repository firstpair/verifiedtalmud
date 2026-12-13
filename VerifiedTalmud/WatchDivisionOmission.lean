import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 56b:3. Rava relies on a teaching explicitly recording bread division but omitting division for the additional offerings.
MODEL: Assume a complete list would mention every division. The inference from silence is conditional on that premise.
-/
namespace Talmud.WatchDivisionOmission
open Catalog

def test (v : Person) (c m p : Prop) := v=«rava» ∧ (c ∧ p → m)

theorem criterion (c m p : Prop) (h : test «rava» c m p) (q : c ∧ ¬m) :
    ¬p := by
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    test «rava» c False p ∧ p ↔ p ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.WatchDivisionOmission
