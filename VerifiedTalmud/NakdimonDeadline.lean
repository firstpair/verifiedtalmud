import VerifiedTalmud.Catalog

namespace Talmud.NakdimonDeadline
open Catalog
set_option autoImplicit false

/- Units are cistern equivalents. Timeliness is a disputed premise. -/
def returned (debtor : Person) (amount : Nat) (onTime : Prop) :=
  debtor = «nakdimon» ∧ amount ≥ 12 ∧ onTime

def credit (debtor : Person) (amount : Nat) (onTime : Prop) :=
  returned debtor amount onTime ∧ amount-12 > 0

theorem dispute_reduces (a : Nat) (t : Prop) (h : 12 < a) :
    credit «nakdimon» a t ↔ t := by
  have hs : a-12 > 0 := by omega
  have ha : a ≥ 12 := by omega
  simp [credit,returned,hs,ha]

theorem surplus_alone_fails (k : Nat) :
    ∃ a, a-12 > k ∧ ¬returned «nakdimon» a False := by
  exact ⟨k+13,by omega,by simp [returned]⟩

theorem settled_without_surplus (a : Nat) (t : Prop) :
    returned «nakdimon» a t ∧ ¬credit «nakdimon» a t ↔ t ∧ a = 12 := by
  unfold credit returned
  constructor
  · rintro ⟨⟨_,h,ht⟩,hn⟩
    have hx : ¬a-12 > 0 := fun ha => hn ⟨⟨rfl,h,ht⟩,ha⟩
    exact ⟨ht,by omega⟩
  · rintro ⟨ht,rfl⟩
    simp [ht]

end Talmud.NakdimonDeadline
