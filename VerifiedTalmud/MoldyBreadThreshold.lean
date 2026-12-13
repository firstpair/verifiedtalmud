import VerifiedTalmud.Catalog

namespace Talmud.MoldyBreadThreshold
open Catalog

/- SOURCE: Pesachim 45b:17–18.
MODELING: For originally human food compare continued classification until dog inedibility with the refusal reported for Rabbi Natan in the intermediate state. Use the common egg threshold and assume human edibility implies dog edibility. -/

def general (amount : Nat) (egg : Nat) (dog : Prop) := dog ∧ egg≤amount

def natan (p : Person) (amount : Nat) (egg : Nat) (human : Prop) := p=«rabbi-natan-habavli» ∧ human ∧ egg≤amount

theorem intermediateStage (amount : Nat) (egg : Nat) (human : Prop) (dog : Prop) : (human → dog) → (¬(general amount egg dog ↔ natan «rabbi-natan-habavli» amount egg human) ↔ dog ∧ ¬human ∧ egg≤amount) := by
  unfold general natan at *
  grind

theorem firstDivergentAmount (amount : Nat) (egg : Nat) (human : Prop) (dog : Prop) : 0<egg → general amount egg dog → ¬natan «rabbi-natan-habavli» amount egg human → ¬general (amount-1) egg dog → amount=egg := by
  unfold general natan at *
  grind

end Talmud.MoldyBreadThreshold
