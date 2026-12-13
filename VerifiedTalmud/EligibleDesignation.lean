import VerifiedTalmud.Catalog

namespace Talmud.EligibleDesignation
open Catalog
set_option autoImplicit false

inductive Child where | son | daughter

def effective (reader speaker : Person) (choice : Child) (sons daughters : Nat) :=
  reader = «rabbi-yochanan-b-napacha» ∧ speaker = «rabbi-yohanan-b-berokah» ∧
    match choice with
    | .son => sons > 0
    | .daughter => sons = 0 ∧ daughters > 0

theorem unique_class (s d : Nat) (h : 0 < s+d) :
    ∃ c, effective «rabbi-yochanan-b-napacha» «rabbi-yohanan-b-berokah» c s d ∧
      ∀ x, effective «rabbi-yochanan-b-napacha» «rabbi-yohanan-b-berokah» x s d → x = c := by
  by_cases hs : s = 0
  · refine ⟨.daughter,⟨rfl,rfl,hs,by omega⟩,?_⟩
    intro x
    cases x <;> simp [effective,hs]
  · refine ⟨.son,⟨rfl,rfl,by change s > 0; omega⟩,?_⟩
    intro x
    cases x <;> simp [effective,hs]

theorem priority (d : Nat) (hd : 0 < d) :
    effective «rabbi-yochanan-b-napacha» «rabbi-yohanan-b-berokah» .daughter 0 d ∧
    ¬effective «rabbi-yochanan-b-napacha» «rabbi-yohanan-b-berokah» .daughter 1 d := by
  simp [effective,hd]

end Talmud.EligibleDesignation
