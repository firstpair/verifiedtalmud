import VerifiedTalmud.Catalog

namespace Talmud.WholeFieldLoss
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 1:2:1.
MODELING: Quantify the difference between losing just the uprooted plants and losing ownership of the entire mixed field in Judah’s narrative. Count units of value. -/

def road (p : Person) (plants : Nat) (removed : Nat) := p=«rabbi-yehudah-b-ilai» ∧ removed=plants

def field (p : Person) (total : Nat) (removed : Nat) := p=«rabbi-yehudah-b-ilai» ∧ removed=total

theorem increment (plants : Nat) (other : Nat) (total : Nat) (removed : Nat) : total=plants+other → field «rabbi-yehudah-b-ilai» total removed → (¬road «rabbi-yehudah-b-ilai» plants removed ↔ other>0) := by
  unfold road field at *
  grind

theorem scaleComparison (plants : Nat) (other : Nat) (total : Nat) (removed : Nat) : total=plants+other → road «rabbi-yehudah-b-ilai» plants removed → (total>2*removed ↔ other>plants) := by
  unfold road at *
  grind

end Talmud.WholeFieldLoss
