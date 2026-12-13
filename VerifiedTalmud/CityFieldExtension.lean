import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 3:4:11. Rabbi Meir includes fields with the other specified properties inside the wall.
MODEL: For a portfolio inside the wall count fields f and other enumerated holdings h. Compare the broader count with the Sages’ count h. Other property types are excluded.
-/
namespace Talmud.CityFieldExtension
open Catalog

def test (v : Person) (f h n : Nat) := v=«rabbi-meir» ∧ (n=f+h)

theorem criterion (f h n : Nat) (q : test «rabbi-meir» f h n) :
    (n=h ↔ f=0) ∧ n-h=f := by
  simp [test] at * <;> grind

theorem boundary (f h n k : Nat) (q : test «rabbi-meir» f h n) (p : k≤f) :
    test «rabbi-meir» (f-k) (h+k) n ∧ n-(h+k)=f-k := by
  simp [test] at * <;> omega

end Talmud.CityFieldExtension
