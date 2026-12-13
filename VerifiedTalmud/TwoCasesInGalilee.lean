import VerifiedTalmud.Catalog
/-! 16:8:4. COUNT A bound on the number of distinct years with cases, allowing both to fall in the same year. -/
namespace Talmud.TwoCasesInGalilee
open Catalog

def occupied (p : Person) (a b y : Nat) := p = «rabban-yochanan-b-zakkai» ∧ (y = a ∨ y = b)

theorem sparse (a b x y z : Nat) (u : occupied «rabban-yochanan-b-zakkai» a b x) (v : occupied «rabban-yochanan-b-zakkai» a b y)
    (w : occupied «rabban-yochanan-b-zakkai» a b z) : x = y ∨ x = z ∨ y = z := by
  unfold occupied at *; omega

theorem quiet (a b : Nat) : ∃ y, 1 ≤ y ∧ y ≤ 18 ∧ ¬ occupied «rabban-yochanan-b-zakkai» a b y := by
  by_cases h : occupied «rabban-yochanan-b-zakkai» a b 1
  · by_cases k : occupied «rabban-yochanan-b-zakkai» a b 2
    · exact ⟨3,by decide,by decide,fun l => by have := sparse a b 1 2 3 h k l; omega⟩
    · exact ⟨2,by decide,by decide,k⟩
  · exact ⟨1,by decide,by decide,h⟩

end Talmud.TwoCasesInGalilee
