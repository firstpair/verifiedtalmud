import VerifiedTalmud.Catalog

namespace Talmud.FestivalRemainder
open Catalog

/- SOURCE: Chagigah 26a:11.
MODELING: Count portions in an opened festival lot. The question is how much may still be sold under the festival purity rule, assuming sales have not exceeded inventory. -/

def allowed (p : Option Person) (stock sold : Nat) :=
  if p=some «rabbi-yehudah-b-ilai» then stock-sold else 0

theorem gap (a b : Nat) : (allowed (some «rabbi-yehudah-b-ilai») a b ≠ allowed none a b) ↔ b<a := by
  simp [allowed] <;> omega

theorem lots (a b c d : Nat) (h : b≤a) (i : d≤c) : allowed (some «rabbi-yehudah-b-ilai») (a+c) (b+d) = allowed (some «rabbi-yehudah-b-ilai») a b + allowed (some «rabbi-yehudah-b-ilai») c d := by
  simp [allowed] <;> omega

end Talmud.FestivalRemainder
