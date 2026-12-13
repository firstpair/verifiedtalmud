import VerifiedTalmud.Catalog

namespace Talmud.PappaReceivable
open Catalog

/- SOURCE: Bava Kamma 104b:4.
MODELING: Treat transfer through the threshold as a reassignment of the whole single claim. Model possible installments without assuming actual recoveries or fees. -/

def balance (p : Person) (received remaining : Nat) :=
 p=«rav-shmuel-b-abba» ∧ received+remaining=12000
def original (p : Person) (debt : Nat) := p=«rav-pappa» ∧ debt=12000

theorem conserve (a b n : Nat) (h : balance «rav-shmuel-b-abba» a b) (k : original «rav-pappa» n) : a+b=n ∧ b=n-a := by
  unfold balance original at *
  grind

theorem transfer (a b k : Nat) : balance «rav-shmuel-b-abba» a (b+k) ↔ balance «rav-shmuel-b-abba» (a+k) b := by
  unfold balance; grind

end Talmud.PappaReceivable
