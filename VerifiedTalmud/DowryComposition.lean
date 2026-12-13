import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 6:3:2. Yose ben Ḥanina explains adding half to cash versus deducting a fifth from goods.
MODEL: Use tenths of a denar to avoid rounding. Compare mixed endowments under the two rates.
-/
namespace Talmud.DowryComposition
open Catalog

def assessed (v : Person) (cash goods : Nat) :=
  if v=«rabbi-yose-b-chanina» then 15*cash+8*goods else 0

theorem breakEven (c g : Nat) :
    10*(c+g)≤assessed «rabbi-yose-b-chanina» c g ↔ 2*g≤5*c := by
  simp [assessed]; omega

theorem unique (c g a b : Nat) (h : c+g=a+b) :
    assessed «rabbi-yose-b-chanina» c g = assessed «rabbi-yose-b-chanina» a b ↔ c=a ∧ g=b := by
  simp [assessed]; omega

theorem exchange (c g k : Nat) (h : k≤g) :
    assessed «rabbi-yose-b-chanina» (c+k) (g-k) = assessed «rabbi-yose-b-chanina» c g + 7*k := by
  simp [assessed]; omega

end Talmud.DowryComposition
