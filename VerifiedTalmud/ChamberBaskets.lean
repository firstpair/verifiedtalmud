import VerifiedTalmud.Catalog
/-! 18:1:2. ANALOGY Use the cited three-seah capacity in the cases of four and five baskets. -/
namespace Talmud.ChamberBaskets
open Catalog

def loadSize (asker : Person) (n : Nat) := if asker = «rav-zera» then 3*n else 0

theorem range (n : Nat) :
    4 ≤ n ∧ n ≤ 5 ↔ loadSize «rav-zera» n = 12 ∨ loadSize «rav-zera» n = 15 := by
  simp [loadSize]; omega

theorem addBasket (n : Nat) : loadSize «rav-zera» (n+1) - loadSize «rav-zera» n = 3 := by
  simp [loadSize]; omega

end Talmud.ChamberBaskets
