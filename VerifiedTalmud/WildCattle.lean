import VerifiedTalmud.Catalog

namespace Talmud.WildCattle
open Catalog
set_option autoImplicit false

def test (p : Person) (o l t : Nat) (c : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((c ∧ o≤t) ∨ (¬c ∧ l≤t))

theorem difference (o l t : Nat) : (test «rabbi-yose-b-chalafta» o l t False ∧ ¬test «rabbi-yose-b-chalafta» o l t True) ↔ l≤t ∧ t<o := by
  unfold test at *
  grind

theorem ordering (o l : Nat) : (∃ t, test «rabbi-yose-b-chalafta» o l t False ∧ ¬test «rabbi-yose-b-chalafta» o l t True) ↔ l<o := by
  unfold test at *
  grind

end Talmud.WildCattle
