import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:3:4. Yose bar Jacob hears a blessing of a thousand thousands for each drop.
MODEL: Treat the phrase literally only for a scaling exercise, without prescribing a count of blessings.
-/
namespace Talmud.RainGratitudeScale
open Catalog

def test (v : Person) (drops thanks : Nat) := v=«rebbi-yose-b-jacob» ∧ thanks=1000000*drops

theorem criterion (d t f u : Nat) (h : test «rebbi-yose-b-jacob» d t) (k : test «rebbi-yose-b-jacob» f u) :
    test «rebbi-yose-b-jacob» (d+f) (t+u) ∧ (d<f ↔ t<u) := by
  simp [test] at * <;> grind

theorem boundary (d t f u : Nat) (h : test «rebbi-yose-b-jacob» d t) (k : test «rebbi-yose-b-jacob» f u) (x : t<u) :
    t+1000000≤u := by
  simp [test] at * <;> grind

end Talmud.RainGratitudeScale
