import VerifiedTalmud.Catalog

namespace Talmud.BorrowerRoute
open Catalog
set_option autoImplicit false

def proceeds (p : Person) (value toOwner toLessee : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ value = toOwner + toLessee ∧ toLessee = 0

theorem difference (v a b : Nat) (h : proceeds «rabbi-yose-b-chalafta» v a b) :
    a = v ∧ (b = v ↔ v = 0) := by
  unfold proceeds at h
  omega

theorem pooled (v w a b c d : Nat) (h : proceeds «rabbi-yose-b-chalafta» (v+w) (a+c) (b+d))
    (balance : v=a+b) : proceeds «rabbi-yose-b-chalafta» v a b ∧ proceeds «rabbi-yose-b-chalafta» w c d := by
  unfold proceeds at *
  simp only [eq_self,true_and]
  omega

end Talmud.BorrowerRoute
