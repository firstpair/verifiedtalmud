import VerifiedTalmud.Catalog

namespace Talmud.PromisedGift
open Catalog

/- SOURCE: Sukkah 46b:10.
MODELING: Quantified illustration of Zeira’s concern. For divisible gifts fulfillment requires the promised amount or more. Ignore other educational issues. -/

def breach (p : Person) (promised : Nat) (delivered : Nat) := p=«rav-zera» ∧ delivered<promised

theorem repairAmount (promised : Nat) (delivered : Nat) (extra : Nat) : ¬breach «rav-zera» promised (delivered+extra) ↔ promised-delivered≤extra := by
  unfold breach at *
  grind

theorem newPromise (promised : Nat) (delivered : Nat) (extra : Nat) : breach «rav-zera» (promised+extra) (delivered+extra) ↔ breach «rav-zera» promised delivered := by
  unfold breach at *
  grind

end Talmud.PromisedGift
