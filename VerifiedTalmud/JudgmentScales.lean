import VerifiedTalmud.Catalog

namespace Talmud.JudgmentScales
open Catalog

/- SOURCE: Arakhin 8b:12–14.
MODELING: Compare the two scale images by allowing an equal downward adjustment of faults or upward adjustment of relative merit. This is an illustrative balance model only. -/

def hide (p : Person) (merits : Nat) (faults : Nat) (weight : Nat) := p=«rabbah-b-nachmani» ∧ merits>faults-weight

def raiseSide (p : Person) (merits : Nat) (faults : Nat) (weight : Nat) := p=«rav-yehudah-b-yechezkel» ∧ merits+weight>faults

theorem weightEquivalence (merits : Nat) (faults : Nat) (weight : Nat) : weight≤faults → (hide «rabbah-b-nachmani» merits faults weight ↔ raiseSide «rav-yehudah-b-yechezkel» merits faults weight) := by
  unfold hide raiseSide at *
  grind

theorem tiedScales (merits : Nat) (faults : Nat) (weight : Nat) : merits=faults → merits>0 → (hide «rabbah-b-nachmani» merits faults weight ∧ raiseSide «rav-yehudah-b-yechezkel» merits faults weight ↔ weight>0) := by
  unfold hide raiseSide at *
  grind

end Talmud.JudgmentScales
