import VerifiedTalmud.Catalog

namespace Talmud.CombinedIntent
open Catalog

/- SOURCE: Menachot 14b:5–6.
MODELING: Measure in half olives. Compare combination for permitting stages alone with inclusion of the specified closer pair, holding other requirements fixed. -/

def strictRule (first : Nat) (second : Nat) (permitting : Prop) := permitting ∧ 2≤first+second

def broad (first : Nat) (second : Nat) := 2≤first+second

theorem trueCombination (first : Nat) (second : Nat) : first<2 → second<2 → (broad first second ↔ first=1 ∧ second=1) := by
  unfold broad at *
  grind

theorem pointOfDispute (first : Nat) (second : Nat) (permitting : Prop) : broad first second ∧ ¬strictRule first second permitting ↔ ¬permitting ∧ 2≤first+second := by
  unfold strictRule broad at *
  grind

end Talmud.CombinedIntent
