import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 5:4:2. Rabbi Akiva has the people repeat Moses’ words while Rabbi Eliezer son of Rabbi Yose HaGelili gives them a fixed refrain.
MODEL: Use arbitrary phrase identifiers. Compare the two lines explicitly exemplified.
-/
namespace Talmud.SongResponsePatterns
open Catalog

def test (v : Person) (f c r : Nat) := v=«rabbi-akiva» ∧ r=c ∨ v=«rabbi-eliezer-b-r-yose-hagelili» ∧ r=f

theorem criterion (f c r : Nat) :
    test «rabbi-akiva» f c r ∧ test «rabbi-eliezer-b-r-yose-hagelili» f c r ↔ f=c ∧ r=c := by
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-r-yose-hagelili»] at * <;> grind

theorem boundary (f c r s : Nat) (q : test «rabbi-akiva» f c r) (k : test «rabbi-eliezer-b-r-yose-hagelili» f c s) :
    r≠s ↔ f≠c := by
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-r-yose-hagelili»] at * <;> grind

end Talmud.SongResponsePatterns
