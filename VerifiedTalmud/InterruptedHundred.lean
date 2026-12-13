import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:9:5. Hiyya counts twenty days, the intervening thirty, then eighty.
MODEL: Parameterize the first block arithmetically while fixing the pause and total. Only the twenty-day case is asserted by the source.
-/
namespace Talmud.InterruptedHundred
open Catalog

def credited (v : Person) (first elapsed : Nat) :=
  if v=«rabbi-chiyya» then min first elapsed + (elapsed-(first+30)) else elapsed

theorem finish (f n : Nat) (h : f<100) :
    100≤credited «rabbi-chiyya» f n ↔ 130≤n := by
  simp [credited]; omega

theorem plateau (f n : Nat) :
    credited «rabbi-chiyya» f n=f ↔ f≤n ∧ n≤f+30 := by
  simp [credited]; omega

theorem remainder (k : Nat) :
    credited «rabbi-chiyya» 20 (50+k)=100 ↔ k=80 := by
  simp [credited]; omega

end Talmud.InterruptedHundred
