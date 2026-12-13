import VerifiedTalmud.Catalog

namespace Talmud.LeviteRentReading
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:11.
MODELING: Use only the explicit rent dispute in the quotation. Assume the available sum covers the charge. The surprising alignment of the preceding attributions remains open. -/

def charged (p : Person) (rent : Nat) (income : Nat) (balance : Nat) := p=«rabbi-yehudah-b-ilai» ∧ income=rent+balance

def free (p : Person) (income : Nat) (balance : Nat) := p=«rabbi-yose-b-chalafta» ∧ balance=income

theorem coincidence (rent : Nat) (income : Nat) (balance : Nat) : charged «rabbi-yehudah-b-ilai» rent income balance ∧ free «rabbi-yose-b-chalafta» income balance ↔ balance=income ∧ rent=0 := by
  unfold charged free at *
  grind

theorem majorityRetained (rent : Nat) (income : Nat) (balance : Nat) : charged «rabbi-yehudah-b-ilai» rent income balance → (2*balance>income ↔ income>2*rent) := by
  unfold charged at *
  grind

end Talmud.LeviteRentReading
