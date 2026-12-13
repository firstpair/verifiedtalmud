import VerifiedTalmud.Catalog
/-! Moed Katan 26a:23–25. SOURCE: Ulla Bira'a relays two responses
for Jerusalem and the Temple. MODEL: anonymous reconciliation in the next
paragraphs. Count new tears separately from extensions in a two-site visit. -/
namespace Talmud.RuinsOrder
open Catalog

inductive Site where | city | temple deriving DecidableEq
open Site

def chain (x y z : Person) := x = «rabbi-helbo» ∧ y = «ulla-of-the-city-of-biraa» ∧ z = «rabbi-elazar-b-pedat»
def fresh (s : Site) := if s = temple then 1 else 2
def extensions (s : Site) := if s = temple then 1 else 0
def responds (p : Person) (n : Nat) := (∃ x z, chain x p z) ∧ n = 2

theorem middle (p : Person) : (∃ x z, chain x p z) ↔ p = «ulla-of-the-city-of-biraa» := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.2.1
  · rintro rfl
    exact ⟨«rabbi-helbo»,«rabbi-elazar-b-pedat»,rfl,rfl,rfl⟩

theorem stable (s : Site) : responds «ulla-of-the-city-of-biraa» (fresh s + extensions s) := by
  refine ⟨(middle _).mpr rfl, ?_⟩
  cases s <;> rfl

theorem freshOnly (s : Site) : responds «ulla-of-the-city-of-biraa» (fresh s) ↔ s = city := by
  unfold responds
  rw [middle]
  cases s <;> simp [fresh]

theorem distinction : fresh temple < fresh city ∧
    responds «ulla-of-the-city-of-biraa» (fresh temple + extensions temple) :=
  ⟨by decide, stable temple⟩

end Talmud.RuinsOrder
