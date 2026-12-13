import VerifiedTalmud.Catalog

namespace Talmud.WallUse
open Catalog

/- SOURCE: Bava Batra 6a:7–8.
MODELING: Ordinary partial use of the added wall. Count chargeable lengths before dividing cost. Exclude corner and beam arrangements where the authorities concede. -/

def charged (p : Person) (used rest : Nat) := if p=«rav-huna» then used+rest else used

theorem extra (u r : Nat) (_h : 0<u) : charged «rav-huna» u r - charged «rav-nachman-b-yaakov» u r = r := by
  have h : «rav-nachman-b-yaakov» ≠ «rav-huna» := by decide
  simp [charged,h]

theorem move (u r x : Nat) : charged «rav-huna» u (x+r) = charged «rav-huna» (u+x) r ∧ charged «rav-nachman-b-yaakov» u (x+r)+x=charged «rav-nachman-b-yaakov» (u+x) r := by
  have h : «rav-nachman-b-yaakov» ≠ «rav-huna» := by decide
  simp [charged,h,Nat.add_assoc]

end Talmud.WallUse
