import VerifiedTalmud.Catalog

namespace Talmud.IncenseReversal
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 3:5:1–3.
MODELING: Use Ila’s explanation that the exceptional action moves in opposite directions. First and last denote the two daily offering stages around incense in each service. Times are ordered slots, not clock readings. -/

def sandwich (p : Person) (first : Nat) (incense : Nat) (last : Nat) := p=«rabbi-ila-jerusalem» ∧ first<incense ∧ incense<last

theorem minimalSpan (first : Nat) (incense : Nat) (last : Nat) : sandwich «rabbi-ila-jerusalem» first incense last → first+2≤last := by
  unfold sandwich at *
  grind

theorem tightSpan (first : Nat) (incense : Nat) (last : Nat) : last=first+2 → (sandwich «rabbi-ila-jerusalem» first incense last ↔ incense=first+1) := by
  unfold sandwich at *
  grind

end Talmud.IncenseReversal
