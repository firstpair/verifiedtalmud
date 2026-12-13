import VerifiedTalmud.Catalog

namespace Talmud.TowerOfCoins
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 2:3:1–2.
MODELING: Use the proposed extension to a single king for a three-coin tower. Compare with the three-king condition for an already stacked find, without deciding the closing question. -/

def strictRule (p : Person) (kings : Nat) := p=«rav-yehudah-b-yechezkel» ∧ kings=3

def extension (p : Person) (kings : Nat) (tower : Prop) := p=«rabbi-elazar-b-pedat» ∧ (kings=3 ∨ (kings=1 ∧ tower))

theorem newlyIncludedFinds (kings : Nat) (tower : Prop) : extension «rabbi-elazar-b-pedat» kings tower ∧ ¬strictRule «rav-yehudah-b-yechezkel» kings ↔ kings=1 ∧ tower := by
  unfold strictRule extension at *
  grind

theorem unmentionedIntermediateCase (kings : Nat) (tower : Prop) : 1≤kings → kings≤3 → tower → (¬extension «rabbi-elazar-b-pedat» kings tower ↔ kings=2) := by
  unfold extension at *
  grind

end Talmud.TowerOfCoins
