import VerifiedTalmud.Catalog

namespace Talmud.InkDistribution
open Catalog
set_option autoImplicit false

def splitInk (p : Person) (u : Prop) (a b c : Nat) := p=«rava» ∧ (2≤a ∨ 2≤b ∨ 2≤c ∨ u ∧ 2≤a+b+c)

theorem difference (a b c : Nat) : (splitInk «rava» True a b c ∧ ¬ splitInk «rava» False a b c) ↔ a≤1 ∧ b≤1 ∧ c≤1 ∧ 2≤a+b+c := by
  unfold splitInk at *
  grind

theorem case : splitInk «rava» True 1 1 1 ∧ ¬ splitInk «rava» False 1 1 1 ∧ splitInk «rava» True 1 1 0 := by
  unfold splitInk at *
  grind

end Talmud.InkDistribution
