import VerifiedTalmud.Catalog

namespace Talmud.LeaseLanguage
open Catalog
set_option autoImplicit false

def lease (p : Person) (n s a b : Nat) := p=«rabbi-yonah» ∧ (s<n ∧ a=n-s ∧ b=n)

theorem loss (n s a b : Nat) (x : lease «rabbi-yonah» n s a b) : b-a=s ∧ (a=b ↔ s=0) := by
  unfold lease at *
  grind

theorem shift (n s t a b c d : Nat) (x : lease «rabbi-yonah» n s a b) (y : lease «rabbi-yonah» n t c d) (h : s<t) : c<a ∧ a-c=t-s ∧ b=d := by
  unfold lease at *
  grind

end Talmud.LeaseLanguage
