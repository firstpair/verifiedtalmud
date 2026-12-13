import VerifiedTalmud.Catalog

namespace Talmud.WavingExchange
open Catalog

/- SOURCE: Kiddushin 36b:4–6.
MODELING: The reciprocal hand analogy supplies an owner in one rite and priest in the other. Hebrew and English differ on the questioner and the contemporary Yoshiah is not securely identified. -/

def wavingExchange (priestHere : Prop) (ownerThere : Prop) (priestThere : Prop) (ownerHere : Prop) := (priestHere → priestThere) ∧ (ownerThere → ownerHere)

theorem criterion (priestThere : Prop) (ownerHere : Prop) : wavingExchange True True priestThere ownerHere ↔ priestThere ∧ ownerHere := by
  unfold wavingExchange at *
  grind

theorem consequence (ownerThere : Prop) : wavingExchange True ownerThere True False ↔ ¬ownerThere := by
  unfold wavingExchange at *
  grind

end Talmud.WavingExchange
