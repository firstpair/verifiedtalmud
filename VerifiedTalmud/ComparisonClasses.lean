import VerifiedTalmud.Catalog

namespace Talmud.ComparisonClasses
open Catalog

/- SOURCE: Chullin 50a:15–16.
MODELING: The concluding comparisons preserve class while dropping exact location. Model Rava’s lung comparison by lung side within one animal class, and Pappa’s tracheal comparison by location within one segment class. Compare only like classes. -/

def comparable (restriction : Option Person) (a b x y : Nat) :=
  a=b ∧ (restriction=none ∨ x=y)

theorem added (a b x y : Nat) : (comparable none a b x y ∧ ¬comparable (some rava) a b x y ∧ ¬comparable (some «rav-pappa») a b x y) ↔ a=b ∧ x≠y := by
  unfold comparable at *
  grind

theorem chain (a b c x y z : Nat) (h : comparable (some «rav-pappa») a b x y) (k : comparable none b c y z) : comparable none a c x z ∧ (comparable (some «rav-pappa») a c x z ↔ y=z) := by
  unfold comparable at *
  grind

end Talmud.ComparisonClasses
