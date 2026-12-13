import VerifiedTalmud.Catalog
/-! 20a:6. Represent each branch by two portions, caught and uncaught. Examine Rav’s reading of a majority of each. -/
namespace Talmud.BranchMajorities
open Catalog

def passes (p : Person) (xs : List (Nat × Nat)) := p = «rav» ∧ ∀ x ∈ xs, x.2 < x.1
theorem total (xs : List (Nat × Nat)) (h : passes «rav» xs) :
    (xs.map Prod.snd).sum + xs.length ≤ (xs.map Prod.fst).sum := by
  have hp := h.2
  clear h
  induction xs with
  | nil => simp
  | cons x l ih =>
    have single := hp x (by simp)
    have := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp; omega
theorem converseFails : let xs := [(5,0),(1,2)]
    (xs.map Prod.snd).sum + xs.length ≤ (xs.map Prod.fst).sum ∧ ¬ passes «rav» xs := by
  simp [passes]

end Talmud.BranchMajorities
