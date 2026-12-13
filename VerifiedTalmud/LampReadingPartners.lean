import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 12b:4. Eleazar distinguishes partners reading the same subject from those reading separately.
MODEL: Restrict to a pair and model the benefit of a shared reading by matching each participant’s subject at a given time.
-/
namespace Talmud.LampReadingPartners
open Catalog

def test (v : Person) (first second : Nat → Nat) := v=«rabbi-elazar-b-pedat» ∧ ∀ t, first t=second t

theorem criterion (a b c : Nat → Nat) (_h : test «rabbi-elazar-b-pedat» a b) (_k : test «rabbi-elazar-b-pedat» b c) :
    test «rabbi-elazar-b-pedat» a c := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat → Nat) (_h : test «rabbi-elazar-b-pedat» a b) (k : Nat) :
    test «rabbi-elazar-b-pedat» (fun t => a (t+k)) (fun t => b (t+k)) := by
  simp [test] at * <;> grind

end Talmud.LampReadingPartners
