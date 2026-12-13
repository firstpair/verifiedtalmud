import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 111b:3. Yose son of Judah distinguishes resident-worker wages and equipment or animal hire.
MODEL: Count the two timing provisions separately. Leave the distinct prohibition of oppression outside this tally.
-/
namespace Talmud.RentalProhibitions
open Catalog

def timed (v : Person) (workers rentals : Nat) :=
  if v=«rabbi-yose-b-yehudah» then workers else 2*(workers+rentals)

theorem recover (w r n : Nat) (h : n=w+r) :
    n-timed «rabbi-yose-b-yehudah» w r=r ∧ timed «rabbi-yose-b-yehudah» w r≤n := by
  simp [timed]; omega

theorem merge (a b c d : Nat) (h : a+b=c+d) :
    timed «rabbi-yose-b-yehudah» a b=timed «rabbi-yose-b-yehudah» c d ↔ b=d := by
  simp [timed]; omega

end Talmud.RentalProhibitions
