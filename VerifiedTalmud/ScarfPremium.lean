import VerifiedTalmud.Catalog

namespace Talmud.ScarfPremium
open Catalog

/- SOURCE: Kiddushin 8a:10–11.
MODELING: Mar son of Rav Ashi’s thirteen for ten illustrates personal valuation. Compare a scaled price premium with a hypothetical minimum, without assuming every priest may assign a higher value or prescribing a conversion to sela. -/

def purchase (p : Person) (market paid : Nat) :=
 p=«mar-b-rav-ashi» ∧ 0<market ∧ 10*paid=13*market

theorem premium (a b : Nat) (h : purchase «mar-b-rav-ashi» a b) : a<b ∧ 10*(b-a)=3*a := by
  unfold purchase at *
  grind

theorem cross (a b n : Nat) (h : purchase «mar-b-rav-ashi» a b) (k : a<n) : n≤b ↔ 10*(n-a)≤3*a := by
  unfold purchase at *
  grind

end Talmud.ScarfPremium
