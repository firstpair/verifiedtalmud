import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:5:3. Jeremiah asks about promising five sela and bringing two. Yose invokes the binding value of a promised guilt offering.
MODEL: compare a fixed amount with a generic lower bound, expressed in the same units by hypothesis. Do not identify two sela with the smaller denominations in 1:5:1.
-/
namespace Talmud.PromisedOffering
open Catalog

def caseOf (asker : Person) (pledge offered : Nat) :=
  asker = «rabbi-yirmeyah» ∧ pledge=5 ∧ offered=2

def adequate (minimum pledge offered : Nat) := minimum ≤ offered ∧ pledge ≤ offered

theorem separating (p g lower : Nat) (q : caseOf «rabbi-yirmeyah» p g) :
    (lower ≤ g ∧ ¬adequate lower p g) ↔ lower≤2 := by
  unfold caseOf at q
  unfold adequate
  omega

theorem shortfall (p g extra : Nat) :
    p≤g+extra ↔ p-g≤extra := by
  omega

theorem fullThreshold (p g : Nat) (q : caseOf «rabbi-yirmeyah» p g)
    (x lower : Nat) (le : lower≤p) : adequate lower p (g+x) ↔ 3≤x := by
  unfold caseOf at q
  unfold adequate
  omega

end Talmud.PromisedOffering
