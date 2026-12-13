import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalProduce
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 4:2:1.
MODELING: For the reciprocity clause compare the first allocation with Yehuda’s reversal. The school indicator does not denote its founder. -/

def received (reciprocal : Prop) (shammai : Prop) := ¬reciprocal ∨ ¬shammai

def reversed (p : Person) (reciprocal : Prop) (shammai : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬reciprocal ∨ shammai)

theorem diagnosticFavor (reciprocal : Prop) (shammai : Prop) : ¬(received reciprocal shammai ↔ reversed «rabbi-yehudah-b-ilai» reciprocal shammai) ↔ reciprocal := by
  unfold received reversed at *
  grind

theorem swapSchools (reciprocal : Prop) (shammai : Prop) : received reciprocal shammai ↔ reversed «rabbi-yehudah-b-ilai» reciprocal (¬shammai) := by
  unfold received reversed at *
  grind

end Talmud.ReciprocalProduce
