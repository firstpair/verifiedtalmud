import VerifiedTalmud.Catalog

namespace Talmud.BeforePassover
open Catalog
set_option autoImplicit false

def binding (p : Person) (s e t : Nat) := s<e ∧ ((p=«rabbi-meir» ∧ t<s) ∨ (p=«rabbi-yose-b-chalafta» ∧ t<e))

theorem interval (s e t : Nat) (k : s<e) : (binding «rabbi-yose-b-chalafta» s e t ∧ ¬binding «rabbi-meir» s e t) ↔ s≤t ∧ t<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold binding at *
  grind

theorem containment (s e t : Nat) (x : binding «rabbi-meir» s e t) : binding «rabbi-yose-b-chalafta» s e t ∧ binding «rabbi-yose-b-chalafta» s e s ∧ ¬binding «rabbi-meir» s e s := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold binding at *
  grind

end Talmud.BeforePassover
