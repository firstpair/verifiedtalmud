import VerifiedTalmud.Catalog

namespace Talmud.WidowElection
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 11:1:4.
MODELING: Compare the two status cases when an explicit election to offset support by earnings has been made. -/

def terms (widow : Prop) (wine : Prop) (accepted : Prop) := (wine ↔ widow) ∧ (accepted ↔ widow)

theorem linkedOutcomes (widow : Prop) (wine : Prop) (accepted : Prop) : terms widow wine accepted → (wine ↔ accepted) := by
  unfold terms at *
  grind

theorem recoverableStatus (widow : Prop) (wine : Prop) (accepted : Prop) : terms widow wine accepted → wine ∨ accepted → widow ∧ wine ∧ accepted := by
  unfold terms at *
  grind

end Talmud.WidowElection
