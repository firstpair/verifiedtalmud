import VerifiedTalmud.Catalog

namespace Talmud.PotReturn
open Catalog

/- SOURCE: Shabbat 38b:2.
MODELING: Record the two situations discussed, with other prerequisites fixed. Restriction attributed to Tadai, permissive report to Yohanan. -/

def strict (held : Prop) (placed : Prop) (other : Prop) := other ∧ held ∧ ¬placed

def wider (p : Person) (held : Prop) (placed : Prop) (other : Prop) := p=«rabbi-yochanan-b-napacha» ∧ other ∧ (held ∨ placed)

theorem extraPermission (held : Prop) (placed : Prop) (other : Prop) : wider «rabbi-yochanan-b-napacha» held placed other ∧ ¬strict held placed other ↔ placed ∧ other := by
  unfold strict wider at *
  grind

theorem reversalImpossible (held : Prop) (placed : Prop) (other : Prop) : strict held placed other → wider «rabbi-yochanan-b-napacha» held placed other := by
  unfold strict wider at *
  grind

end Talmud.PotReturn
