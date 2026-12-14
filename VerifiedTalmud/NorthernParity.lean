import VerifiedTalmud.Catalog

namespace Talmud.NorthernParity
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:2:21.
MODELING: Use ordinal ranks and a cutoff supplied by the interpreter of Yose's qualification. No exact date or treatment of the Jehu dynasty is assumed. Use parity only through the supplied limit. -/

def equalRule (p : Person) (israel : Nat) (judah : Nat) (period : Nat) (limit : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (period≤limit → ¬israel<judah ∧ ¬judah<israel)

theorem strictInequality (israel : Nat) (judah : Nat) (period : Nat) (limit : Nat) : equalRule «rebbi-yose-b-rebbu-abun» israel judah period limit → israel≠judah → limit<period := by
  unfold equalRule at *
  grind

theorem openLaterCases (period : Nat) (limit : Nat) : limit<period → ∀ a b : Nat, equalRule «rebbi-yose-b-rebbu-abun» a b period limit := by
  unfold equalRule at *
  grind

end Talmud.NorthernParity
