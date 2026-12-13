import VerifiedTalmud.Catalog

namespace Talmud.PartnerGifts
open Catalog
set_option autoImplicit false

/-! Only the status of the second partner's contribution. -/
inductive Input where | assigned | silent | unassigned

def second (p : Option Person) (i : Input) (first due : Nat) :=
  match i with
  | .assigned => False
  | .unassigned => True
  | .silent => p = some «rabbi-akiva» ∨
      (p = some «rabbi-yose-b-chalafta» ∧ first < due)

theorem silence (i : Input) (x d : Nat) :
    second (some «rabbi-akiva») i x d ∧ ¬second none i x d ↔ i = .silent := by
  cases i <;> simp [second]

theorem local_alignment (x d : Nat) :
    (second (some «rabbi-yose-b-chalafta») .silent x d ↔
     second (some «rabbi-akiva») .silent x d) ↔ x < d := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  simp [second,h]

theorem minimum_changes (x small large : Nat) :
    second (some «rabbi-yose-b-chalafta») .silent x large ∧
      ¬second (some «rabbi-yose-b-chalafta») .silent x small ↔
      small ≤ x ∧ x < large := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  simp [second,h]
  omega

theorem agreement_domain (allowed : Nat → Prop) (d : Nat) :
    (∀ x, allowed x → (second (some «rabbi-yose-b-chalafta») .silent x d ↔
                        second none .silent x d)) ↔
    ∀ x, allowed x → d ≤ x := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  simp [second,h]

theorem recover (a b : Nat) :
    (∀ x, second (some «rabbi-yose-b-chalafta») .silent x a ↔
      second (some «rabbi-yose-b-chalafta») .silent x b) ↔ a = b := by
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  simp only [second,Option.some.injEq,h,false_or, true_and]
  constructor
  · intro k
    have i := k a
    have j := k b
    omega
  · rintro rfl x
    rfl

end Talmud.PartnerGifts
