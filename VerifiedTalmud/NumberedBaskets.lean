import VerifiedTalmud.Catalog

namespace Talmud.NumberedBaskets
open Catalog
set_option autoImplicit false

def queue (p : Person) (a b c : Nat) := p=«rabbi-yose-b-chalafta» ∧ a<b ∧ b<c

theorem priority (a b c : Nat) (h : queue «rabbi-yose-b-chalafta» a b c) : a=min a (min b c) ∧ a+2≤c := by
  unfold queue at *
  grind

theorem priorityGap (a b c : Nat) (x : queue «rabbi-yose-b-chalafta» a b c) : (b+1≤c) ∧ a<c ∧ ¬queue «rabbi-yose-b-chalafta» c b a := by
  unfold queue at *
  grind

end Talmud.NumberedBaskets
