import VerifiedTalmud.Catalog

namespace Talmud.ForestOption
open Catalog

/- SOURCE: Makkot 8a:13–15.
MODELING: Separate Rava’s initial test for an instrumental act from his replacement argument about discretionary entry. Use hypothetical dependence on prepared wood and independent freedom to decline entry. No general principle for all commandments is assumed. -/

def optional (p : Person) (revised : Bool) (substitute free : Prop) :=
  p = rava ∧ if revised then free else substitute

theorem comparison (s f : Prop) :
    (optional rava false s f ↔ optional rava true s f) ↔ (s ↔ f) := by
  simp [optional]

theorem independent :
    ¬∃ rule : Prop → Prop, ∀ s f, rule (optional rava false s f) ↔ optional rava true s f := by
  rintro ⟨g,h⟩
  have x := h True True
  have y := h True False
  simp [optional] at x y
  contradiction

theorem contradiction (s f duty : Prop) (entry : optional rava true s f)
    (required : duty → ¬f) : ¬duty := by
  simp [optional] at entry
  exact fun h => required h entry

end Talmud.ForestOption
