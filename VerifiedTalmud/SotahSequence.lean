import VerifiedTalmud.Catalog

namespace Talmud.SotahSequence
open Catalog

/- SOURCE: Sotah 19a:8.
MODELING: For the two completed actions compare strict order only. Shimon accepts a completed reversal despite directing the offering first. Equal timestamps are unresolved. -/

def reversal (p : Person) (offer : Nat) (drink : Nat) := p=«shimon-bar-yochai» ∧ ((offer<drink ∨ drink<offer) ∧ ¬offer<drink)

theorem criterion (offer : Nat) (drink : Nat) : reversal «shimon-bar-yochai» offer drink ↔ drink < offer := by
  unfold reversal at *
  grind

theorem consequence (offer : Nat) (drink : Nat) (h : reversal «shimon-bar-yochai» offer drink) (d : Nat) : offer<drink+d ↔ offer-drink<d := by
  unfold reversal at *
  grind

end Talmud.SotahSequence
