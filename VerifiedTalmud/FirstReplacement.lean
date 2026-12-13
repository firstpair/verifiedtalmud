import VerifiedTalmud.Catalog

namespace Talmud.FirstReplacement
open Catalog
set_option autoImplicit false

def first (p : Person) (a b c : Nat) := p=«rabbi-yose-b-chalafta» ∧ (a<b ∧ c=a)

theorem exclude (a b c : Nat) (x : first «rabbi-yose-b-chalafta» a b c) : c<b ∧ ¬first «rabbi-yose-b-chalafta» a b b := by
  unfold first at *
  grind

theorem independence (a b c d : Nat) (x : first «rabbi-yose-b-chalafta» a b c) (y : a<d) : first «rabbi-yose-b-chalafta» a d c ∧ c<d := by
  unfold first at *
  grind

end Talmud.FirstReplacement
