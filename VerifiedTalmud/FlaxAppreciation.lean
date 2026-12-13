import VerifiedTalmud.Catalog

namespace Talmud.FlaxAppreciation
open Catalog

/- SOURCE: Bava Kamma 103a:4–6.
MODELING: Rav’s resale condition distinguishes identification as the buyer’s flax. Compare collecting the current price with the original price, assuming appreciation. -/

def flaxAppreciation (p : Person) (identified : Prop) (original : Nat) (resale : Nat) := p=rav ∧ (identified ∧ original<resale)

theorem criterion (identified : Prop) (original : Nat) (resale : Nat) : flaxAppreciation rav identified original resale ↔ identified ∧ 0<resale-original := by
  unfold flaxAppreciation at *
  grind

theorem consequence (identified : Prop) (original : Nat) (resale : Nat) (h : flaxAppreciation rav identified original resale) (d : resale=2*original) : resale-original=original ∧ 0<original := by
  unfold flaxAppreciation at *
  grind

end Talmud.FlaxAppreciation
