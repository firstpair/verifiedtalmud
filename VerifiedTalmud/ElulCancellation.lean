import VerifiedTalmud.Catalog

namespace Talmud.ElulCancellation
open Catalog

/- SOURCE: Shabbat 148b:8–10.
MODELING: Follow the response to Idi’s objection without assigning a generation. The case is an ordinary weekday retrospectively if Elul was full. Collectibility here is before remission on the restrictive hypothesis. -/

def cases (fullMonth : Prop) (collectible : Prop) (cancelled : Prop) := (cancelled ↔ fullMonth) ∧ (collectible ↔ fullMonth)

theorem noCourtRecovery (fullMonth : Prop) (collectible : Prop) (cancelled : Prop) : cases fullMonth collectible cancelled → ¬(collectible ∧ ¬cancelled) := by
  unfold cases at *
  grind

theorem nonremission  : cases False False False ∧ ¬cases False True False := by
  unfold cases at *
  grind

end Talmud.ElulCancellation
