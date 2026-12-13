import VerifiedTalmud.Catalog
/-! 21b:12. LOWER BOUND Count Moses and Aaron separately from the plural “sons.” The proof concerns the numerical reading of the citation. -/
namespace Talmud.FourWashings
open Catalog

def basis (teacher first second : Person) (sons total : Nat) :=
  teacher = «rabbi-yose-b-chanina» ∧ first = «moses» ∧ second = «aaron» ∧ 2 ≤ sons ∧ total = sons+2

theorem possible (n : Nat) :
    (∃ s, basis «rabbi-yose-b-chanina» «moses» «aaron» s n) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨s,h⟩; unfold basis at h; omega
  · intro h; exact ⟨n-2,rfl,rfl,rfl,by omega,by omega⟩

theorem exactMin (s : Nat) :
    basis «rabbi-yose-b-chanina» «moses» «aaron» s 4 ↔ s = 2 := by simp [basis]; omega

end Talmud.FourWashings
