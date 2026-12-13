import VerifiedTalmud.Catalog

namespace Talmud.SecondHearing
open Catalog
set_option autoImplicit false

/- True indexes the non-Israelite case. The incident does not by
   itself establish its own disputed classification. -/
def precedent (king speaker : Person) (R : Bool → Prop) (kind : Bool) :=
  king = «hezekiah» ∧ speaker = «rabshakeh» ∧ R kind

theorem force (k : Bool) :
    (∀ R, precedent «hezekiah» «rabshakeh» R k → R true) ↔ k = true := by
  constructor
  · intro f
    exact f (fun b => k = b) ⟨rfl,rfl,rfl⟩
  · rintro rfl R h
    exact h.2.2

theorem both_cases (R : Bool → Prop) :
    (∀ k, precedent «hezekiah» «rabshakeh» R k) ↔
    R true ∧ R false := by
  constructor
  · exact fun h => ⟨(h true).2.2,(h false).2.2⟩
  · intro h k
    exact ⟨rfl,rfl,by cases k; exact h.2; exact h.1⟩

end Talmud.SecondHearing
