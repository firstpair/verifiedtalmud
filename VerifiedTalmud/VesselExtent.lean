import VerifiedTalmud.Catalog
/-! SOURCE Zevachim 96b:13–15. DISPUTE Abaye distinguishes how much of a vessel is treated. MODELING Treat surfaces as an arbitrary predicate on locations in one vessel. Rava’s alternative about liquids is separate. -/
namespace Talmud.VesselExtent
open Catalog

def sufficient (p : Person) (holy : Prop) (used washed : Nat → Prop) :=
  p = «abaye» ∧ ∀ n, (holy ∨ used n) → washed n
theorem implication (u w : Nat → Prop) (h : sufficient «abaye» True u w) :
    sufficient «abaye» False u w := ⟨rfl,fun n _ => h.2 n (Or.inl trivial)⟩
theorem distinguish (u : Nat → Prop) :
    (∃ w, sufficient «abaye» False u w ∧ ¬sufficient «abaye» True u w) ↔ ∃ n, ¬u n := by
  constructor
  · rintro ⟨w,k,d⟩
    apply Classical.byContradiction
    intro no
    exact d ⟨rfl,fun n _ => k.2 n (Or.inr (Classical.byContradiction (fun h => no ⟨n,h⟩)))⟩
  · rintro ⟨n,h⟩
    exact ⟨u,⟨rfl,fun _ a => a.resolve_left id⟩,fun k => h (k.2 n (Or.inl trivial))⟩
theorem whole (u : Nat → Prop) (all : ∀ n, u n) (w : Nat → Prop) :
    sufficient «abaye» True u w ↔ sufficient «abaye» False u w :=
  ⟨implication u w,fun k => ⟨rfl,fun n _ => k.2 n (Or.inr (all n))⟩⟩

end Talmud.VesselExtent
