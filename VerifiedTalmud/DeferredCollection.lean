import VerifiedTalmud.Catalog

namespace Talmud.DeferredCollection
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 5:1:12.
MODELING: Model only the distinction between forbearance and waiver in Hanina's homily. Assume collection occurs at a finite time strictly later than assessment. -/

def defer (due : Nat) (collection : Nat) := due<collection

def unpaid (due : Nat) (now : Nat) (collection : Nat) := due≤now ∧ now<collection

theorem delayWitness (due : Nat) (collection : Nat) : defer due collection → unpaid due due collection ∧ ¬unpaid due collection collection := by
  unfold defer unpaid at *
  grind

theorem endOfDelay (due : Nat) (now : Nat) (collection : Nat) : unpaid due now collection → ∀ d : Nat, ¬unpaid due (now+d) collection ↔ collection-now≤d := by
  unfold unpaid at *
  grind

end Talmud.DeferredCollection
