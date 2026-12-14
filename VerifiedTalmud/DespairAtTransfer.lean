import VerifiedTalmud.Catalog

namespace Talmud.DespairAtTransfer
open Catalog

/- SOURCE: Bava Kamma 68a:18–19.
MODELING: Use an irreversible change of possession and an irreversible onset of despair. Formalize Zevid’s buyer-stage explanation without disambiguating homonymous speakers. Ties are treated as buyer-stage. -/

def buyerStage (transfer : Nat) (despair : Nat) := transfer≤despair

theorem contrastingPossession (transfer : Nat) (despair : Nat) : buyerStage transfer despair → ∀ t : Nat, ¬buyerStage t despair → transfer<t := by
  unfold buyerStage at *
  grind

theorem delayTolerance (transfer : Nat) (despair : Nat) : buyerStage transfer despair → ∀ delay : Nat, buyerStage (transfer+delay) despair ↔ delay≤despair-transfer := by
  unfold buyerStage at *
  grind

end Talmud.DespairAtTransfer
