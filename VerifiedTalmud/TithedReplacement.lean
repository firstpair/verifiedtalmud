import VerifiedTalmud.Catalog

namespace Talmud.TithedReplacement
open Catalog

/- SOURCE: Pesachim 57a:2–3.
MODELING: Read the father's promise distributively over two poor recipients. Each surrenders a vegetable load and is offered twice that amount already tithed. Stock means available tithed produce. Do not identify the father or treat replacement as an obligation in all cases. -/

def undertaking (leftLoad : Nat) (rightLoad : Nat) (stock : Nat) (leftGift : Nat) (rightGift : Nat) := leftGift=2*leftLoad ∧ rightGift=2*rightLoad ∧ leftGift+rightGift≤stock

theorem feasiblePromise (leftLoad : Nat) (rightLoad : Nat) (stock : Nat) : (∃ x y : Nat, undertaking leftLoad rightLoad stock x y) ↔ 2*(leftLoad+rightLoad)≤stock := by
  unfold undertaking
  constructor
  · grind
  · intro h
    exact ⟨2*leftLoad,2*rightLoad,rfl,rfl,by grind⟩

theorem netGain (leftLoad : Nat) (rightLoad : Nat) (stock : Nat) (leftGift : Nat) (rightGift : Nat) : undertaking leftLoad rightLoad stock leftGift rightGift → (leftGift-leftLoad)+(rightGift-rightLoad)=leftLoad+rightLoad ∧ (leftGift<rightGift ↔ leftLoad<rightLoad) := by
  unfold undertaking at *
  grind

end Talmud.TithedReplacement
