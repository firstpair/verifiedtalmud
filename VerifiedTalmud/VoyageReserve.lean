import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 10a:19. Gamliel and Joshua take bread. Joshua's additional flour becomes useful when the voyage lasts longer.
MODEL: integer rations, no spoilage, two initial stocks and a shared flour reserve. No claim about the astronomical explanation.
-/
namespace Talmud.VoyageReserve
open Catalog

def shortfall (bread need : Nat) := need - bread
def supply (a b : Person) (first second reserve need : Nat) :=
  a = «rabban-gamliel» ∧ b = «rabbi-yehoshua-b-hananyah» ∧
  shortfall first need + shortfall second need ≤ reserve

theorem allocation (x y r n : Nat) :
    supply «rabban-gamliel» «rabbi-yehoshua-b-hananyah» x y r n ↔
      ∃ a b, a+b ≤ r ∧ n ≤ x+a ∧ n ≤ y+b := by
  simp [supply,shortfall]
  constructor
  · intro h
    exact ⟨n-x,n-y,by omega⟩
  · rintro ⟨a,b,_,_,_⟩
    omega

theorem equalStocks (bread r n : Nat) :
    supply «rabban-gamliel» «rabbi-yehoshua-b-hananyah» bread bread r n ↔
      n ≤ bread+r/2 := by
  simp [supply,shortfall]
  omega

theorem reserveEssential (x y n r : Nat) (h : x < n) :
    supply «rabban-gamliel» «rabbi-yehoshua-b-hananyah» x y r n ↔
      n-x ≤ r ∧ n ≤ y + (r-(n-x)) := by
  simp [supply,shortfall]
  omega

end Talmud.VoyageReserve
