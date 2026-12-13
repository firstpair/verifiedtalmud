import VerifiedTalmud.Catalog
/-! 16a:4. SOURCE order of the three visitors. MODELING ranks are natural numbers below three. -/
namespace Talmud.DosaDelegation
open Catalog

def queue (p q r : Nat) := p < q ∧ q < r ∧ r < 3
def visits (seat : Person → Nat) := queue (seat «rabbi-yehoshua-b-hananyah») (seat «rabbi-elazar-b-azaryah») (seat «rabbi-akiva»)

theorem ranks (s : Person → Nat) : visits s ↔ s «rabbi-yehoshua-b-hananyah» = 0 ∧ s «rabbi-elazar-b-azaryah» = 1 ∧ s «rabbi-akiva» = 2 := by
  unfold visits queue
  omega

theorem separate (s : Person → Nat) (h : visits s) :
    s «rabbi-yehoshua-b-hananyah» ≠ s «rabbi-akiva» ∧ s «rabbi-elazar-b-azaryah» ≠ s «rabbi-akiva» ∧ s «rabbi-elazar-b-azaryah» ≠ s «rabbi-yehoshua-b-hananyah» := by
  unfold visits queue at h
  omega

theorem satisfiable : ∃ s : Person → Nat, visits s := by
  refine ⟨fun p => if p = «rabbi-yehoshua-b-hananyah» then 0 else if p = «rabbi-elazar-b-azaryah» then 1 else 2, ?_⟩
  unfold visits queue
  decide

end Talmud.DosaDelegation
