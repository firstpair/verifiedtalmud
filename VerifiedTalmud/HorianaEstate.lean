import VerifiedTalmud.Catalog

namespace Talmud.HorianaEstate
open Catalog
set_option autoImplicit false

/- Keep inherited capital apart from later earnings. -/
def ledger (subject : Person) (thousands later pooled personal : Nat) :=
  subject = «rebbi-horiana-brother-of-rebbi-samuel-b-sosartai» ∧
  2 ≤ thousands ∧ pooled + personal = 1000*thousands + later ∧
  1000*thousands ≤ pooled ∧ personal ≤ later

def separated (authority : Person) (later personal : Nat) :=
  authority = «rabbi-ammi» ∧ later = personal

theorem partition (k l p a : Nat)
    (h : ledger «rebbi-horiana-brother-of-rebbi-samuel-b-sosartai» k l p a) :
    separated «rabbi-ammi» l a ↔ p = 1000*k := by
  unfold ledger at h
  simp [separated]
  omega

theorem inheritance_insufficient (k l : Nat) (h : 2 ≤ k) (a : 0 < l) :
    ∃ p q x y,
      ledger «rebbi-horiana-brother-of-rebbi-samuel-b-sosartai» k l p x ∧
      ledger «rebbi-horiana-brother-of-rebbi-samuel-b-sosartai» k l q y ∧
      p ≠ q := by
  refine ⟨1000*k,1000*k+l,l,0,?_⟩
  simp [ledger,h]
  omega

end Talmud.HorianaEstate
