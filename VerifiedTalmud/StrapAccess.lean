import VerifiedTalmud.Catalog

namespace Talmud.StrapAccess
open Catalog

/- SOURCE: Eruvin 35a:8–10.
MODELING: Use the explanation of Abaye and Rava. The stipulated utensil is outside Yose’s two exceptions. Ordinary use is required under Nehemiah. A separate means of access makes this disagreement immaterial. -/

def access (p : Person) (other available ordinary : Prop) :=
  other ∨ (available ∧ (p=«rabbi-yose-b-chalafta» ∨ ordinary))

theorem gap (a b c : Prop) : (access «rabbi-yose-b-chalafta» a b c ∧ ¬access «rabbi-nehemiyah» a b c) ↔ ¬a ∧ b ∧ ¬c := by
  have h : «rabbi-nehemiyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold access; grind

theorem robust (a b : Prop) : (∀ c : Prop, access «rabbi-nehemiyah» a b c) ↔ a := by
  have h : «rabbi-nehemiyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold access
  constructor
  · intro k; specialize k False; grind
  · grind

end Talmud.StrapAccess
