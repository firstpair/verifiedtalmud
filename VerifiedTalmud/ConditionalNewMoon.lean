import VerifiedTalmud.Catalog

namespace Talmud.ConditionalNewMoon
open Catalog

/- SOURCE: Eruvin 39a:11.
MODELING: Read Dosa’s two prayers as statements about possible dates. This does not assume the sages approved the conditional formulation. -/

def first (p : Person) (start : Nat) (date : Nat) := p=«rabbi-dosa-b-harkinas» ∧ (date=start ∨ date=start+1)

def following (p : Person) (date : Nat) (second : Nat) := p=«rabbi-dosa-b-harkinas» ∧ (date=second ∨ date+1=second)

theorem stableAlternatives (start : Nat) (date : Nat) (second : Nat) : second=start+1 → (first «rabbi-dosa-b-harkinas» start date ↔ following «rabbi-dosa-b-harkinas» date second) := by
  unfold first following at *
  grind

theorem missedDay (start : Nat) (date : Nat) (second : Nat) : second=start+2 → (first «rabbi-dosa-b-harkinas» start date ∧ following «rabbi-dosa-b-harkinas» date second ↔ date=start+1) := by
  unfold first following at *
  grind

end Talmud.ConditionalNewMoon
