import VerifiedTalmud.Catalog

namespace Talmud.SingleDeedOrder
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:7:4.
MODELING: Compare the reports for a single document by the two orders of acquisition. Use strict chronology and leave simultaneous acquisition unclassified. -/

def invalidCase (p : Person) (wife : Nat) (husband : Nat) (valid : Prop) := p=«rabbi-ila-jerusalem» ∧ (wife<husband → ¬valid)

def validCase (wife : Nat) (husband : Nat) (valid : Prop) := husband<wife → valid

theorem apparentContradictionResolved (wife : Nat) (husband : Nat) (valid : Prop) : invalidCase «rabbi-ila-jerusalem» wife husband valid → validCase wife husband valid → wife≠husband → (valid ↔ husband<wife) := by
  unfold invalidCase validCase at *
  grind

theorem undecidedBoundary (wife : Nat) (husband : Nat) : (invalidCase «rabbi-ila-jerusalem» wife husband True ∧ validCase wife husband True ∧ invalidCase «rabbi-ila-jerusalem» wife husband False ∧ validCase wife husband False) ↔ wife=husband := by
  unfold invalidCase validCase at *
  grind

end Talmud.SingleDeedOrder
