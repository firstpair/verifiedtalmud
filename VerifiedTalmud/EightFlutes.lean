import VerifiedTalmud.Catalog

namespace Talmud.EightFlutes
open Catalog
set_option autoImplicit false

/- A day carries a Sabbath residue modulo seven. -/
def schedule (via : Person) (start n : Nat) :=
  via = «rabbi-yose-b-yehudah» ∧ 4+n = 12 ∧
    ∃ i, i < n ∧ (start+i)%7 = 0

theorem unavoidable (start : Nat) : schedule «rabbi-yose-b-yehudah» start 8 := by
  refine ⟨rfl,rfl,(start+6)/7*7-start,?_⟩
  omega

theorem twice_iff (s : Nat) :
    (∃ a b, a < b ∧ b < 8 ∧ (s+a)%7 = 0 ∧ (s+b)%7 = 0) ↔ s%7 = 0 := by
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · exact fun h => ⟨0,7,by omega⟩

theorem no_exclusion (s : Nat) (plays : Nat → Prop)
    (h : schedule «rabbi-yose-b-yehudah» s 8)
    (allDays : ∀ i, i < 8 → plays i) :
    ¬∀ i, i < 8 → (s+i)%7 = 0 → ¬plays i := by
  obtain ⟨_,_,i,hi,e⟩ := h
  exact fun f => f i hi e (allDays i hi)

end Talmud.EightFlutes
