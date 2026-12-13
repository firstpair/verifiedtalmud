import VerifiedTalmud.Catalog

namespace Talmud.FlockExemptions
open Catalog
set_option autoImplicit false

def beyond (p : Person) (wolves : Nat) (outbreak brought : Prop) :=
  ¬brought ∧ (wolves = 2 ∨ (wolves = 1 ∧ p = «rabbi-yehudah-b-ilai» ∧ outbreak))

theorem exception (n : Nat) (o b : Prop) :
    beyond «rabbi-yehudah-b-ilai» n o b ∧ ¬beyond «rabbi-yehudah-b-ilai» n False b ↔ n = 1 ∧ o ∧ ¬b := by
  unfold beyond
  grind

theorem reconciliation (o b : Prop) :
    beyond «rabbi-yehudah-b-ilai» 1 o b ∧ beyond «rabbi-yehudah-b-ilai» 2 o b ↔ o ∧ ¬b := by
  unfold beyond
  grind

end Talmud.FlockExemptions
