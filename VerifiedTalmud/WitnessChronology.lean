import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 72b:8-11. Abaye dates disqualification to false testimony and Rava to the later finding.
MODEL: Use inclusive starting instants and hold unrelated grounds absent.
-/
namespace Talmud.WitnessChronology
open Catalog

def test (v : Person) (testimony finding other : Nat) := (if v=«abaye» then testimony else finding)≤other

theorem difference (t f x : Nat) :
    (test «abaye» t f x ∧ ¬test «rava» t f x) ↔ t≤x ∧ x<f := by
  simp [test,«abaye»,«rava»] at * <;> omega

theorem identity (t f : Nat) :
    (∀ x, test «abaye» t f x ↔ test «rava» t f x) ↔ t=f := by
  constructor
  · intro p; have a:=p t; have b:=p f; simp [test,«abaye»,«rava»] at a b; omega
  · intro p x; simp [test,«abaye»,«rava»,p]

end Talmud.WitnessChronology
