import VerifiedTalmud.Catalog

namespace Talmud.CaptivityTwoStandards
open Catalog

/- SOURCE: Ketubot 36b:6–9.
MODELING: Rabbi Yohanan compares the fine ruling of Rabbi Yehuda with Rabbi Dosa's teruma ruling. Model Rabba's two possible limits as objections to extending either positive ruling across both domains. The predicates refer to availability of the fine or of teruma in the stated cases. -/

def givens (p : Person) (fineY : Prop) (foodD : Prop) := p=«rabbi-yochanan-b-napacha» ∧ fineY ∧ foodD

def possibleSplit (p : Person) (foodY : Prop) (fineD : Prop) := p=«rabbah-b-nachmani» ∧ (¬foodY ∨ ¬fineD)

def sameResults (fineY : Prop) (foodY : Prop) (fineD : Prop) (foodD : Prop) := (fineY ↔ fineD) ∧ (foodY ↔ foodD)

theorem testOfAlignment (fineY : Prop) (foodY : Prop) (fineD : Prop) (foodD : Prop) : givens «rabbi-yochanan-b-napacha» fineY foodD → (¬sameResults fineY foodY fineD foodD ↔ possibleSplit «rabbah-b-nachmani» foodY fineD) := by
  unfold givens possibleSplit sameResults at *
  grind

theorem independentReservations (fineY : Prop) (foodD : Prop) : givens «rabbi-yochanan-b-napacha» fineY foodD → possibleSplit «rabbah-b-nachmani» True False ∧ possibleSplit «rabbah-b-nachmani» False True ∧ ¬sameResults fineY True False foodD ∧ ¬sameResults fineY False True foodD := by
  unfold givens possibleSplit sameResults at *
  grind

end Talmud.CaptivityTwoStandards
