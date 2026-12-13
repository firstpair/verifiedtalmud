import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 50b:5. Rabbi Eliezer changes both blessing and availability for handwashing with dilution. The Sages keep the diluted pair throughout.
MODEL: Code the vine blessing and handwashing permission together, holding other circumstances fixed.
-/
namespace Talmud.WineTransition
open Catalog

def test (v : Person) (diluted vine wash : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (vine ↔ diluted) ∧ (wash ↔ ¬diluted)

theorem exclude (d v w : Prop) (h : test «rabbi-eliezer-b-hyrcanus» d v w) :
    ¬(v ↔ w) := by
  simp [test] at * <;> grind

theorem recover (d v w : Prop) (h : test «rabbi-eliezer-b-hyrcanus» d v w) :
    (v ∧ ¬w) ↔ d := by
  simp [test] at * <;> grind

end Talmud.WineTransition
