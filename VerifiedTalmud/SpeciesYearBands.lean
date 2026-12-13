import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 19b:5-7. Rabbi Yishmael puts the goat, ewe and cow or donkey in successive age bands. Rabbi Akiva objects from other signs.
MODEL: Model the initial rule for an unknown prior birth only. Years are completed years, with cutoffs one, two and three.
-/
namespace Talmud.SpeciesYearBands
open Catalog

def test (v : Person) (limit years : Nat) := v=«rabbi-yishmael-b-elisha» ∧ years<limit

theorem middle (n : Nat) :
    (test «rabbi-yishmael-b-elisha» 2 n ∧ ¬test «rabbi-yishmael-b-elisha» 1 n) ↔ n=1 := by
  simp [test] at * <;> omega

theorem spread (n : Nat) :
    (test «rabbi-yishmael-b-elisha» 3 n ∧ ¬test «rabbi-yishmael-b-elisha» 1 n) ↔ (test «rabbi-yishmael-b-elisha» 3 n ∧ ¬test «rabbi-yishmael-b-elisha» 2 n) ∨ (test «rabbi-yishmael-b-elisha» 2 n ∧ ¬test «rabbi-yishmael-b-elisha» 1 n) := by
  simp [test] at * <;> omega

end Talmud.SpeciesYearBands
