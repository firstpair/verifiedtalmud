import VerifiedTalmud.Catalog

namespace Talmud.HoduCush
open Catalog

/- SOURCE: Megillah 11a:20.
MODELING: Model the endpoints and adjacency readings for Ahasuerus in units where adjacency is distance one. Leave the allocation to Rav and Samuel unresolved. -/

def readings (p : Person) (span : Nat) (distance : Nat) := p=«ahasuerus» ∧ (distance=span ∨ distance=1)

theorem distinctInterpretations (span : Nat) (distance : Nat) : span>1 → readings «ahasuerus» span distance → (distance≠1 ↔ distance=span) := by
  unfold readings at *
  grind

theorem undeterminedDistance (span : Nat) : span>1 → readings «ahasuerus» span span ∧ readings «ahasuerus» span 1 ∧ span≠1 := by
  unfold readings at *
  grind

end Talmud.HoduCush
