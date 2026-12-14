import VerifiedTalmud.Catalog

namespace Talmud.SnakeEmendation
open Catalog

/- SOURCE: Bava Kamma 16b:1–2.
MODELING: Restrict to the listed animals. Compare reading also as making the snake subject to the same tameness exception with the emended unconditional exception for the snake. -/

def same (tame : Prop) (forewarned : Prop) := forewarned ↔ ¬tame

def corrected (tame : Prop) (snake : Prop) (forewarned : Prop) := forewarned ↔ snake ∨ ¬tame

theorem decisiveCase (tame : Prop) (snake : Prop) (forewarned : Prop) : ¬(same tame forewarned ↔ corrected tame snake forewarned) ↔ snake ∧ tame := by
  unfold same corrected at *
  grind

theorem limitsOfTestimony (tame : Prop) (snake : Prop) (forewarned : Prop) : (tame → corrected tame snake forewarned → (forewarned ↔ snake)) ∧ corrected False True True ∧ corrected False False True := by
  unfold corrected at *
  grind

end Talmud.SnakeEmendation
