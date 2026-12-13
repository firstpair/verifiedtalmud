import VerifiedTalmud.Catalog

namespace Talmud.TyrianAward
open Catalog

/- SOURCE: Bava Kamma 90b:6–8.
MODELING: Yose the Galilean’s maneh in this ruling is Tyrian. Count independent awards in Tyrian dinars, one hundred per maneh. Leave judicial qualification aside. -/

def amount (p : Person) (awards : Nat) := if p=«rabbi-yose-hagelili» then awards*100 else 0

theorem recover (n : Nat) : amount «rabbi-yose-hagelili» n / 100=n := by
  simp [amount]

theorem residue (m n r : Nat) (h : 0<r ∧ r<100) : amount «rabbi-yose-hagelili» m≠amount «rabbi-yose-hagelili» n+r := by
  simp [amount]; omega

end Talmud.TyrianAward
