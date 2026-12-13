import VerifiedTalmud.Catalog
/-! 14b:11. COUNT Rav Pappa partitions the eight instances by whether they lead to an offering. Indices start at one. -/
namespace Talmud.LaterAwareness
open Catalog

def counted (p : Person) (n : Nat) : Bool := decide (p = «rav-pappa» ∧ 4 < n ∧ n ≤ 8)

theorem pairing (n : Nat) (l : 1 ≤ n) (h : n ≤ 4) :
    counted «rav-pappa» n = false ∧ counted «rav-pappa» (n+4) = true := by simp [counted]; omega

theorem partition : ((List.range 8).map (·+1) |>.filter (counted «rav-pappa»)) = [5,6,7,8] := by decide

end Talmud.LaterAwareness
