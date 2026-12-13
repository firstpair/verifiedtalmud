import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:3:6. Hiyya bar Titus as quoted by the rabbis of Caesarea in the discussion of Bar Yudani's uncovered spiced wine.
MODEL: Test the exact fraction in the supplied English, one third of the total. Alternative ratio to a separate wine portion kept distinct. Pure arithmetic.
-/
namespace Talmud.SpicedThird
open Catalog

def third (v : Person) (spice wine : Nat) :=
  v = «rebbi-hiyya-b-titus» ∧ 3 * spice = spice + wine

theorem ratio (s w : Nat) :
    third «rebbi-hiyya-b-titus» s w ↔ w = 2*s := by
  simp [third]; omega

theorem distinct (s w : Nat) (h : 0 < s) (q : w = 3*s) :
    ¬ third «rebbi-hiyya-b-titus» s w := by
  rw [ratio]
  omega

theorem combine (a b c d : Nat) (h : third «rebbi-hiyya-b-titus» a b) :
    third «rebbi-hiyya-b-titus» (a+c) (b+d) ↔ third «rebbi-hiyya-b-titus» c d := by
  simp only [ratio] at *
  omega

end Talmud.SpicedThird
