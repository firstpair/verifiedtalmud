import VerifiedTalmud.Catalog

namespace Talmud.DraggedPouch
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 3:4:4.
MODELING: Test the coincidence explanation under Yose ben Abun’s qualification to pouches ordinarily acquired by dragging. No general rule for smaller ones is inferred. -/

def exceptional (p : Person) (acquisition : Nat) (exitTime : Nat) (large : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ large ∧ acquisition=exitTime

def earlier (acquisition : Nat) (exitTime : Nat) := acquisition<exitTime

theorem orderAlternative (acquisition : Nat) (exitTime : Nat) (large : Prop) : large → acquisition≤exitTime → (exceptional «rebbi-yose-b-rebbu-abun» acquisition exitTime large ↔ ¬earlier acquisition exitTime) := by
  unfold exceptional earlier at *
  grind

theorem earlierAcquisition (acquisition : Nat) (exitTime : Nat) (large : Prop) : exceptional «rebbi-yose-b-rebbu-abun» acquisition exitTime large → acquisition>0 → earlier (acquisition-1) exitTime ∧ ¬exceptional «rebbi-yose-b-rebbu-abun» (acquisition-1) exitTime large := by
  unfold exceptional earlier at *
  grind

end Talmud.DraggedPouch
