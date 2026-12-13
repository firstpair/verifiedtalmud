import VerifiedTalmud.Catalog

namespace Talmud.SignatureQuarters
open Catalog

/- SOURCE: Bava Batra 57a:1–3.
MODELING: Use Ashi’s arithmetic. Normalize the total to four equal units. The surviving signer supplies two and his brother half of the missing signature’s weight. The comparison family supplies half. -/

def weights (p : Person) (q doc years : Nat) := p=«rav-ashi» ∧ doc=2*q+q ∧ years=2*q

theorem extra (q d y : Nat) (h : weights «rav-ashi» q d y) : d-y=q := by
  unfold weights at *
  grind

theorem majority (q d y : Nat) (h : weights «rav-ashi» q d y) (k : q>0) : 2*d>4*q ∧ 2*y=4*q := by
  unfold weights at *
  grind

end Talmud.SignatureQuarters
