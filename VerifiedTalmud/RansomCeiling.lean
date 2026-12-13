import VerifiedTalmud.Catalog

namespace Talmud.RansomCeiling
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:6:4.
MODELING: Apply the stated price cap in the clause with Shimon ben Gamliel’s welfare rationale. No inference on the separate rescue clause. -/

def within (p : Person) (rate : Nat) (offer : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ offer≤rate

theorem lastIncrement (rate : Nat) (offer : Nat) : within «rabban-shimon-b-gamliel-(ii)» rate offer ∧ ¬within «rabban-shimon-b-gamliel-(ii)» rate (offer+1) ↔ offer=rate := by
  unfold within at *
  grind

theorem rateChanges (rate : Nat) (offer : Nat) (extra : Nat) : ¬within «rabban-shimon-b-gamliel-(ii)» rate offer → (within «rabban-shimon-b-gamliel-(ii)» (rate+extra) offer ↔ offer-rate≤extra) := by
  unfold within at *
  grind

end Talmud.RansomCeiling
