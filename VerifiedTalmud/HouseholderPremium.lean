import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 51a:6-8. The buyers in Rava's and Ḥisda’s cases pay the high asking price expecting a refund denied for personal possessions.
MODEL: Use half-units so the two offers in the silk case are eleven and twelve. Compare with the available lower offer.
-/
namespace Talmud.HouseholderPremium
open Catalog

def net (v : Person) (scale refund : Nat) :=
  if v=«rava» ∨ v=«rav-chisda» then 12*scale-refund else 0

theorem breakEven (n r : Nat) :
    net «rava» n r ≤ 11*n ↔ n≤r := by
  simp [net]; omega

theorem parallelCosts (n : Nat) :
    net «rav-chisda» (10*n) 0 - 110*n = 10*(net «rava» n 0-11*n) := by
  simp [net]; omega

end Talmud.HouseholderPremium
