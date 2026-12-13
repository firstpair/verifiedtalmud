import VerifiedTalmud.Catalog

namespace Talmud.ExemptionChain
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:3:1–2.
MODELING: Model repeated co-wife exemption as inheritance of a Boolean status along the certain chain. A doubtful link interrupts the argument. Do not infer full release from the separate doubtful case. -/

def carried : List Bool → Bool
 | [] => true
 | c :: cs => c && carried cs

theorem certain (n : Nat) : carried (List.replicate n true) = true := by
  induction n <;> simp_all [List.replicate_succ,carried]

theorem uncertain (a b : List Bool) : carried (a ++ false :: b) = false := by
  induction a <;> simp_all [carried]

end Talmud.ExemptionChain
