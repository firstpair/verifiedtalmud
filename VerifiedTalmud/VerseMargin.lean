import VerifiedTalmud.Catalog

namespace Talmud.VerseMargin
open Catalog
set_option autoImplicit false

def frame (p : Person) (a b x y : Nat) := p=«rabbi-shimon-b-lakish» ∧ (0<a ∧ a≤b ∧ x+1=a ∧ y=b+1)

theorem length (a b x y : Nat) (s : frame «rabbi-shimon-b-lakish» a b x y) : y-x+1=(b-a+1)+2 ∧ x<a ∧ b<y := by
  unfold frame at *
  grind

theorem adjacent (a b x y k : Nat) (s : frame «rabbi-shimon-b-lakish» a b x y) (l : a≤k) (r : k≤b) : x<k ∧ k<y ∧ ¬ frame «rabbi-shimon-b-lakish» a b x k ∧ ¬ frame «rabbi-shimon-b-lakish» a b k y := by
  unfold frame at *
  grind

end Talmud.VerseMargin
