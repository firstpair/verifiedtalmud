import VerifiedTalmud.Catalog
/-! 116b:1–2,7. Distinguish explaining the three items from raising an item in Rava’s instruction. Necessity only, with no converse about the full Haggadah. -/
namespace Talmud.ThreeExplanations
open Catalog

inductive Item | pesach | matza | maror deriving DecidableEq
open Item
def required (p : Person) (x : Item) := p = «rava» ∧ x ≠ pesach
def explains (l : List Item) := ∀ x, x ∈ l
theorem omitted (l : List Item) (only : ∀ x ∈ l, required «rava» x) : ¬explains l :=
  fun e => (only pesach (e pesach)).2 rfl
theorem restore (l : List Item) :
    explains (pesach :: l) ↔ ∀ x, required «rava» x → x ∈ l := by
  constructor
  · intro e x h; exact (List.mem_cons.mp (e x)).resolve_left h.2
  · intro h x; by_cases eq : x = pesach
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons.mpr (.inr (h x ⟨rfl,eq⟩))
theorem count (l : List Item) (h : explains l) :
    ∃ x ∈ l, ¬required «rava» x := ⟨pesach,h pesach,fun k => k.2 rfl⟩

end Talmud.ThreeExplanations
