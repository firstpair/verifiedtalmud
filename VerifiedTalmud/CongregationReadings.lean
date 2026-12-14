import VerifiedTalmud.Catalog

namespace Talmud.CongregationReadings
open Catalog

/- SOURCE: Horayot 5a:12–15.
MODELING: Count each independent derivation as one use and each analogy across two occurrences as two. Model only capacity, leaving the content of the derivations separate. -/

def judah (p : Person) (independent : Nat) (analogies : Nat) := p=«rabbi-yehudah-b-ilai» ∧ independent+2*analogies≤4

def shimon (p : Person) (independent : Nat) (analogies : Nat) := p=«shimon-bar-yochai» ∧ independent+2*analogies≤3

theorem tightGap (independent : Nat) (analogies : Nat) : judah «rabbi-yehudah-b-ilai» independent analogies ∧ ¬shimon «shimon-bar-yochai» independent analogies ↔ independent+2*analogies=4 := by
  unfold judah shimon at *
  grind

theorem afterSharedUse (independent : Nat) (analogies : Nat) : shimon «shimon-bar-yochai» independent analogies → 1≤independent → 1≤analogies → independent=1 ∧ analogies=1 ∧ judah «rabbi-yehudah-b-ilai» (independent+1) analogies := by
  unfold judah shimon at *
  grind

end Talmud.CongregationReadings
