import VerifiedTalmud.Catalog

namespace Talmud.HaggaiChain
open Catalog

/- SOURCE: Pesachim 17a:3–6.
MODELING: Rav counts four transfers and Shmuel adds an intervening contact. Compare the two counts at a general maximum degree and specialize to fourth-degree sacred impurity. -/

def reached (p : Person) (listed bound : Nat) := listed+(if p=«shmuel-(amora)» then 1 else 0)≤bound

theorem edge (n b : Nat) : reached rav n b ∧ ¬reached «shmuel-(amora)» n b ↔ n=b := by
  have h : rav ≠ «shmuel-(amora)» := by decide
  simp [reached,h]; omega

theorem answer : reached rav 4 4 ∧ ¬reached «shmuel-(amora)» 4 4 := by
  exact (edge 4 4).2 rfl

end Talmud.HaggaiChain
