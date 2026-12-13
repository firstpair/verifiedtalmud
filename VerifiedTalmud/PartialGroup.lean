import VerifiedTalmud.Catalog

namespace Talmud.PartialGroup
open Catalog

/- SOURCE: Pesachim 61b:1–3.
MODELING: Compare the two analogies raised in Rabbah’s argument for a mixed group. Treat disqualification of some versus all as competing sufficient grounds for a nonempty group. -/

def partialGroup (p : Person) (affected : Nat) (others : Nat) := p=«rabbah-b-nachmani» ∧ (0<affected ∧ others=0)

theorem criterion (affected : Nat) (others : Nat) : 0<affected ∧ ¬partialGroup «rabbah-b-nachmani» affected others ↔ 0<affected ∧ 0<others := by
  unfold partialGroup at *
  grind

theorem consequence (affected : Nat) (others : Nat) : (0<affected ↔ partialGroup «rabbah-b-nachmani» affected others) ↔ affected=0 ∨ others=0 := by
  unfold partialGroup at *
  grind

end Talmud.PartialGroup
