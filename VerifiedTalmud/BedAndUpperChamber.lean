import VerifiedTalmud.Catalog

namespace Talmud.BedAndUpperChamber
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:1:2.
MODELING: Use the answer distinguishing an additional chamber from the under-bed case in Rabbi Yehuda's view. Hold other conditions fixed. Space denotes the independent space required for the upper occupancy objection. -/

def account (p : Person) (space : Prop) (occupied : Prop) (valid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (valid ↔ ¬(space ∧ occupied))

def unqualified (occupied : Prop) (valid : Prop) := valid ↔ ¬occupied

theorem occupiedCase (space : Prop) (occupied : Prop) (valid : Prop) : account «rabbi-yehudah-b-ilai» space occupied valid → occupied → (valid ↔ ¬space) := by
  unfold account at *
  grind

theorem limitsOfAnalogy (space : Prop) (occupied : Prop) (valid : Prop) : account «rabbi-yehudah-b-ilai» space occupied valid → (¬unqualified occupied valid ↔ occupied ∧ ¬space) := by
  unfold account unqualified at *
  grind

end Talmud.BedAndUpperChamber
