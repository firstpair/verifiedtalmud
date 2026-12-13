import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:4:1-2. Rabbi Jonathan’s qualification limits the burial dispute to one orientation on a slope.
MODEL: Use distinct integer elevations for the two reported locations. Exclude the separate level and double-slope questions.
-/
namespace Talmud.BurialLocation
open Catalog

def test (v : Person) (head trunk : Nat) := if v=«rabbi-akiva» then max head trunk else trunk

theorem gap (a b : Nat) :
    test «rabbi-akiva» a b-test «rabbi-eliezer-b-hyrcanus» a b=a-b ∧ (test «rabbi-eliezer-b-hyrcanus» a b≠test «rabbi-akiva» a b ↔ b<a) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> omega

theorem reversal (a b : Nat) (h : a≠b) :
    test «rabbi-akiva» a b=test «rabbi-akiva» b a ∧ test «rabbi-eliezer-b-hyrcanus» a b≠test «rabbi-eliezer-b-hyrcanus» b a := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> omega

end Talmud.BurialLocation
