import VerifiedTalmud.Catalog

namespace Talmud.SpeechReward
open Catalog

/- SOURCE: Horayot 10b:19.
MODELING: Use only Rabbi Yohanan's opening maxim, before the comparison continues on the next folio. Treat each instance of gracious speech as sufficient for some reward. No converse or quantity is asserted. -/

def maxim (p : Person) (fineA : Prop) (paidA : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (fineA → paidA)

theorem missingReward (fineA : Prop) (fineB : Prop) (paidA : Prop) (paidB : Prop) : maxim «rabbi-yochanan-b-napacha» fineA paidA → maxim «rabbi-yochanan-b-napacha» fineB paidB → paidA → ¬paidB → ¬fineB ∧ maxim «rabbi-yochanan-b-napacha» True paidA ∧ maxim «rabbi-yochanan-b-napacha» False paidA := by
  unfold maxim at *
  grind

theorem incompleteComparison (fineA : Prop) (fineB : Prop) (paidA : Prop) (paidB : Prop) : fineA → fineB → (maxim «rabbi-yochanan-b-napacha» fineA paidA ∧ maxim «rabbi-yochanan-b-napacha» fineB paidB ↔ paidA ∧ paidB) := by
  unfold maxim at *
  grind

end Talmud.SpeechReward
