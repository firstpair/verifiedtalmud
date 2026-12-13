import VerifiedTalmud.Catalog

namespace Talmud.WeeklyLegacy
open Catalog

/- SOURCE: Taanit 21a:5–7.
MODELING: Use Ilfa’s attribution to Meir. Assume the sons need a sela weekly and the estate can pay. Measure one sela as two shekels in this case. Distinguish a stated ceiling from naming successor heirs. -/

def payment (reader authority : Person) (limit successors : Prop) (weeks amount : Nat) :=
 reader=«ilfa» ∧ authority=«rabbi-meir» ∧
 (((limit ∨ successors) ∧ amount=weeks) ∨ (¬limit ∧ ¬successors ∧ amount=2*weeks))

theorem small (l s : Prop) (n a : Nat) (h : payment «ilfa» «rabbi-meir» l s n a) (k : 0<n) : a=n ↔ l ∨ s := by
  unfold payment at *
  grind

theorem saving (n a b : Nat) (h : payment «ilfa» «rabbi-meir» False False n a) (k : payment «ilfa» «rabbi-meir» False True n b) : a-b=n := by
  unfold payment at *
  grind

end Talmud.WeeklyLegacy
