import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 141b:20. Rabbi Yehuda permits lifting the teruma from a one-in-101 mixture.
MODEL: Use proportional quantities from the English explanation, remove the original teruma measure in bulk and distinguish this from physically identifying its contents.
-/
namespace Talmud.TerumaLift
open Catalog

def liftable (v : Person) (gift total : Nat) :=
  v=«rabbi-yehudah-b-ilai» ∧ 0<gift ∧ 101*gift≤total

theorem capacity (g t : Nat) (h : 0<g) :
    liftable «rabbi-yehudah-b-ilai» g t ↔ g≤t/101 := by
  simp [liftable]; omega

theorem margin (g t : Nat) (h : liftable «rabbi-yehudah-b-ilai» g t) :
    100*g≤t-g ∧ (t-g)-100*g=t-101*g ∧ (liftable «rabbi-yehudah-b-ilai» (g+1) t ↔ 101≤t-101*g) := by
  simp [liftable] at *; omega

end Talmud.TerumaLift
