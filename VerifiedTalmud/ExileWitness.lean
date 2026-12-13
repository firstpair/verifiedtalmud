import VerifiedTalmud.Catalog

namespace Talmud.ExileWitness
open Catalog
set_option autoImplicit false

/- Distinguish literal childlessness from absence of royal succession. -/
def laterChild (reader son : Person) (children kings : Nat) :=
  reader = «rabbi-yochanan-b-napacha» ∧ son = «shaltiel» ∧
  0 < children ∧ kings ≤ children

theorem two_claims (n k : Nat)
    (h : laterChild «rabbi-yochanan-b-napacha» «shaltiel» n k) :
    n ≠ 0 ∧ (k = 0 → k < n) := by
  unfold laterChild at h
  omega

theorem succession_underdetermined (n : Nat) (h : 0 < n) :
    ∃ x y, laterChild «rabbi-yochanan-b-napacha» «shaltiel» n x ∧
      laterChild «rabbi-yochanan-b-napacha» «shaltiel» n y ∧ x=0 ∧ 0<y := by
  exact ⟨0,1,by simp [laterChild,h]; omega⟩

end Talmud.ExileWitness
