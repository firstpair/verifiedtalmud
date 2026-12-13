import VerifiedTalmud.Catalog

namespace Talmud.CounterfactualBooks
open Catalog

/- SOURCE: Nedarim 22b:3.
MODELING: Represent the counterfactual five books and Joshua as a one-way condition. No converse from the six alone is assumed. -/

def account (pentateuch : Nat) (landBook : Nat) (others : Nat) (total : Nat) := pentateuch=5 ∧ landBook=1 ∧ total=pentateuch+landBook+others

def conditional (others : Nat) (sinned : Prop) := ¬sinned → others=0

theorem contrapositive (pentateuch : Nat) (landBook : Nat) (others : Nat) (total : Nat) (sinned : Prop) : account pentateuch landBook others total → conditional others sinned → 6<total → sinned ∧ 0<others := by
  unfold account conditional at *
  grind

theorem sixIsInconclusive (pentateuch : Nat) (landBook : Nat) (others : Nat) (total : Nat) : account pentateuch landBook others total → total=6 → conditional others True ∧ conditional others False := by
  unfold account conditional at *
  grind

end Talmud.CounterfactualBooks
