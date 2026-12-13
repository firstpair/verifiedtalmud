import VerifiedTalmud.Catalog
/-! 71b:2. DISTINCTION Abaye separates the sizes of the two groups. Their membership need not be disjoint. -/
namespace Talmud.TwoAndThree
open Catalog

def groups (p : Person) (shared total : Nat) := p = «abaye» ∧ shared ≤ 2 ∧ total + shared = 2 + 3

theorem sizes (n : Nat) : (∃ k, groups «abaye» k n) ↔ 3 ≤ n ∧ n ≤ 5 := by
  constructor
  · rintro ⟨k,h⟩; unfold groups at h; omega
  · intro h; exact ⟨5-n,rfl,by omega,by omega⟩

theorem overlap (k n : Nat) (h : groups «abaye» k n) :
    (n = 3 ↔ k = 2) ∧ (n = 5 ↔ k = 0) := by unfold groups at h; omega

end Talmud.TwoAndThree
