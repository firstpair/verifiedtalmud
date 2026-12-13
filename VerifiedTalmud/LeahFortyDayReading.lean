import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 60a:13. An alternative reading places Leah’s episode within the first forty days and distinguishes an initial three-day interval.
MODEL: Index elapsed days from zero and isolate the interval from three up to forty, excluding the endpoint. This is a textual convention only.
-/
namespace Talmud.LeahFortyDayReading
open Catalog

def test (v : Person) (start now : Nat) := v=«leah» ∧ start+3≤now ∧ now<start+40

theorem criterion (s n k : Nat) (_h : test «leah» s n) :
    test «leah» s (n+k) ↔ k<40-(n-s) := by
  simp [test] at * <;> grind

theorem boundary (s n : Nat) :
    test «leah» s n ∧ test «leah» s (n+36) ↔ n=s+3 := by
  simp [test] at * <;> grind

end Talmud.LeahFortyDayReading
