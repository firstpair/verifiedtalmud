import VerifiedTalmud.Catalog

namespace Talmud.PotterInterval
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 3:5:1–2.
MODELING: Test Yohanan’s question about allowing the first potter time to stand. Use a symbolic recovery interval without deciding the second potter’s case. -/

def elapsed (p : Person) (fall next recovery : Nat) := p=«rabbi-yochanan-b-napacha» ∧ fall+recovery≤next

theorem duration (a b r : Nat) (h : a≤b) : elapsed «rabbi-yochanan-b-napacha» a b r ↔ r≤b-a := by
  unfold elapsed at *
  grind

theorem gap (a b r s : Nat) : elapsed «rabbi-yochanan-b-napacha» a b r ∧ ¬elapsed «rabbi-yochanan-b-napacha» a b s ↔ a+r≤b ∧ b<a+s := by
  unfold elapsed at *
  grind

end Talmud.PotterInterval
