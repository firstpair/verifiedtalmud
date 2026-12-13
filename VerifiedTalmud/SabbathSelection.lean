import VerifiedTalmud.Catalog

namespace Talmud.SabbathSelection
open Catalog

/- SOURCE: Beitzah 16a:4.
MODELING: Use Shammai’s replacement when a strictly better candidate appears. Model the quality order by natural numbers and keep the first at a tie as a convention. -/

def choice (p : Person) (first : Nat) (second : Nat) (kept : Nat) (eaten : Nat) := p=Person.shammai ∧ ((first<second ∧ kept=second ∧ eaten=first) ∨ (second≤first ∧ kept=first ∧ eaten=second))

theorem bestRetained (first : Nat) (second : Nat) (kept : Nat) (eaten : Nat) : choice Person.shammai first second kept eaten → kept≥first ∧ kept≥second ∧ kept+eaten=first+second := by
  unfold choice at *
  grind

theorem tieDetection (first : Nat) (second : Nat) (kept : Nat) (eaten : Nat) : choice Person.shammai first second kept eaten → (kept=eaten ↔ first=second) := by
  unfold choice at *
  grind

end Talmud.SabbathSelection
