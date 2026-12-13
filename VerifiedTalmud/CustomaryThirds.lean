import VerifiedTalmud.Catalog

namespace Talmud.CustomaryThirds
open Catalog

/- SOURCE: Bava Metzia 110a:10–12.
MODELING: Use Abaye’s account of the actual disagreement. The crop contains six equal units per block. The owner claims a third and the worker a half. Only the two customs discussed are compared. -/

def share (p : Person) (half : Bool) (blocks : Nat) :=
  if p=«rav-nachman-b-yaakov» ∧ half then 3*blocks else 2*blocks

theorem difference (n : Nat) :
    share «rav-nachman-b-yaakov» true n - share «rav-yehudah-b-yechezkel» true n = n := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  simp [share,ne]
  omega

theorem agreement (n : Nat) (b : Bool) :
    (share «rav-nachman-b-yaakov» b n = share «rav-yehudah-b-yechezkel» b n) ↔
    n=0 ∨ b=false := by
  have ne : «rav-yehudah-b-yechezkel» ≠ «rav-nachman-b-yaakov» := by decide
  cases b <;> simp [share,ne] <;> omega

theorem equalDivision (n : Nat) (b : Bool) (h : 0<n) :
    (share «rav-nachman-b-yaakov» b n = 6*n-share «rav-nachman-b-yaakov» b n) ↔ b=true := by
  cases b <;> simp [share] <;> omega

end Talmud.CustomaryThirds
