import VerifiedTalmud.Catalog

namespace Talmud.CompanionStudent
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:1:15.
MODELING: In Rabbi Yohanan's reported case compare a teacher and ordinary student counted as one with the suggested colleague-student explanation. Assume remaining members count independently. -/

def panel (p : Person) (others : Nat) (seats : Nat) (votes : Nat) (peer : Prop) := p=«rabbi-yochanan-b-napacha» ∧ seats=others+2 ∧ ((peer ∧ votes=others+2) ∨ (¬peer ∧ votes=others+1))

theorem independentCount (others : Nat) (seats : Nat) (votes : Nat) (peer : Prop) : panel «rabbi-yochanan-b-napacha» others seats votes peer → (votes=seats ↔ peer) := by
  unfold panel at *
  grind

theorem onlyPossibleDeficit (others : Nat) (seats : Nat) (votes : Nat) (peer : Prop) : panel «rabbi-yochanan-b-napacha» others seats votes peer → votes<seats → seats=votes+1 ∧ ¬peer := by
  unfold panel at *
  grind

end Talmud.CompanionStudent
