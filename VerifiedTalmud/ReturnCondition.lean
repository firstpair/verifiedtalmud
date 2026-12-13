import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma  9:1:4. Zeira on loss and Rav Hisda on gain are complementary.
MODELING: one unit scale for condition, otherwise unchanged animal.
The equality case is the common boundary of the two rules.
-/
namespace Talmud.ReturnCondition
open Catalog

def due (view : Person) (old now result : Nat) :=
  (view = «rav-zera» ∧ now ≤ old ∧ result = now + (old - now)) ∨
  (view = «rav-chisda» ∧ old ≤ now ∧ result = now)

theorem combined (a b r : Nat) :
    (due «rav-zera» a b r ∨ due «rav-chisda» a b r) ↔ r = max a b := by
  simp [due, «rav-zera», «rav-chisda»]
  omega

theorem separateReturns (a b c d x y : Nat)
    (loss : due «rav-zera» a b x) (gain : due «rav-chisda» c d y) :
    x + y - max (a+c) (b+d) = min (a-b) (d-c) := by
  simp [due, «rav-zera», «rav-chisda»] at *
  omega

theorem pooling (a b c d x y z : Nat)
    (l : due «rav-zera» a b x) (g : due «rav-chisda» c d y)
    (pool : due «rav-zera» (a+c) (b+d) z ∨ due «rav-chisda» (a+c) (b+d) z) :
    x+y = z ↔ a=b ∨ c=d := by
  rw [combined] at pool
  simp [due, «rav-zera», «rav-chisda»] at *
  omega

end Talmud.ReturnCondition
