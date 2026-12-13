import VerifiedTalmud.Catalog

namespace Talmud.ScaldOrder
open Catalog
set_option autoImplicit false

/- The two attributed preparation labels and the two schools.
   Numerical comparisons use the juxtaposed reports, not a reconciliation. -/
def classifications (via : Person) (water flour shammai hillel : Nat) :=
  via = «rabbi-yishmael-b-yose» ∧ shammai = flour ∧ hillel = water

theorem identifying (w f s h : Nat)
    (a : classifications «rabbi-yishmael-b-yose» w f s h) :
    (s = h ↔ w = f) ∧ s+h = w+f := by
  obtain ⟨_,rfl,rfl⟩ := a
  omega

theorem oven_agreement (w f s h ovens : Nat)
    (a : classifications «rabbi-yishmael-b-yose» w f s h) :
    s = ovens ∧ h = ovens ↔ w = ovens ∧ f = ovens := by
  obtain ⟨_,rfl,rfl⟩ := a
  omega

theorem same_totals (k : Nat) (h : k > 0) :
    ∃ n, classifications «rabbi-yishmael-b-yose» k k n n ∧
      n > 0 ∧ n < k+k :=
  ⟨k,⟨rfl,rfl,rfl⟩,by omega⟩

end Talmud.ScaldOrder
