import VerifiedTalmud.Catalog

namespace Talmud.ReaderPreference
open Catalog

/- SOURCE: Megillah 21b:12–14.
MODELING: Conditional on ten verses and at least three each. Pappa commends the first taking four, while the alternatives are also praised. -/

def praised (p : Person) (first : Nat) (middle : Nat) (last : Nat) := p=«rav-pappa» ∧ first=4 ∧ middle≥3 ∧ last≥3 ∧ first+middle+last=10

theorem forcedRemainder (first : Nat) (middle : Nat) (last : Nat) : praised «rav-pappa» first middle last → middle=3 ∧ last=3 := by
  unfold praised at *
  grind

theorem alternativePraise (first : Nat) (middle : Nat) (last : Nat) : first≥3 → middle≥3 → last≥3 → first+middle+last=10 → ¬praised «rav-pappa» first middle last → middle=4 ∨ last=4 := by
  unfold praised at *
  grind

end Talmud.ReaderPreference
