import VerifiedTalmud.Catalog

namespace Talmud.CombinedWarnings
open Catalog

/- SOURCE: Bava Metzia 115b:3–4.
MODELING: For the one or two specific prohibitions discussed compare counting a single general clause in addition under Rava with excluding it under Abaye. -/

def combinedWarnings (p : Person) (specific : Nat) (count : Nat) :=
 (p=rava ∧ (1≤specific ∧ specific≤2 ∧ count=specific+1)) ∨ (p=abaye ∧ (1≤specific ∧ specific≤2 ∧ count=specific))

theorem contrast (specific : Nat) (count : Nat) : (count=3 ∧ combinedWarnings rava specific count) ↔ count=3 ∧ specific=2 := by
  have ne : rava ≠ abaye := by decide
  unfold combinedWarnings; grind

theorem intersection (specific : Nat) (count : Nat) : ¬(combinedWarnings rava specific count ∧ combinedWarnings abaye specific count) := by
  have ne : rava ≠ abaye := by decide
  unfold combinedWarnings; grind

end Talmud.CombinedWarnings
