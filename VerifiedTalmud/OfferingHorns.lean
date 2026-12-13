import VerifiedTalmud.Catalog

namespace Talmud.OfferingHorns
open Catalog

/- SOURCE: Menachot 107b:15–18.
MODELING: Compare Zeiri’s six distinct classes with a hypothetical equal-capacity implementation of Johanan’s crowding rationale. Capacity is analytical. Neither report supplies a coin limit. -/

def sufficient (p : Person) (horns capacity total : Nat) :=
 (p=«rabbi-yochanan-b-napacha» ∧ total≤horns*capacity) ∨ (p=«zeiri» ∧ 6≤horns)

theorem allSix (c n : Nat) : sufficient «rabbi-yochanan-b-napacha» 6 c n ∧ ¬sufficient «rabbi-yochanan-b-napacha» 5 c n ↔ 5*c<n ∧ n≤6*c := by
  have ne : «rabbi-yochanan-b-napacha»≠«zeiri» := by decide
  unfold sufficient; grind

theorem gap (c n : Nat) : sufficient «zeiri» 6 c n ∧ ¬sufficient «rabbi-yochanan-b-napacha» 6 c n ↔ 6*c<n := by
  have ne : «rabbi-yochanan-b-napacha»≠«zeiri» := by decide
  unfold sufficient; grind

theorem opposite (c n : Nat) : sufficient «rabbi-yochanan-b-napacha» 5 c n ∧ ¬sufficient «zeiri» 5 c n ↔ n≤5*c := by
  have ne : «rabbi-yochanan-b-napacha»≠«zeiri» := by decide
  unfold sufficient; grind

end Talmud.OfferingHorns
