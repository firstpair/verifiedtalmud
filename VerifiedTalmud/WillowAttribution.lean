import VerifiedTalmud.Catalog

namespace Talmud.WillowAttribution
open Catalog
set_option autoImplicit false

/- A partial record, not a complete table of the sages' views.
   Each Boolean choice of topic is true for willow, false for water. -/
def citation (speaker : Person) (willow written : Prop) :=
  (speaker = «rabbi-yochanan-b-napacha» ∧ ¬written) ∨
  (speaker = «abba-shaul» ∧ willow ∧ written) ∨
  (speaker = «rabbi-akiva» ∧ ¬willow ∧ written)

theorem unique_challenger (t : Prop) (a b : Person)
    (x : citation a t True) (y : citation b t True) : a = b := by
  unfold citation at *
  grind

theorem both_reports (t : Prop) :
    citation «rabbi-yochanan-b-napacha» t False ∧
    (citation «abba-shaul» t True ∨ citation «rabbi-akiva» t True) := by
  by_cases h : t <;> simp [citation,h]

theorem topic_needed :
    ¬∃ p, citation p True True ∧ citation p False True := by
  have h : «abba-shaul» ≠ «rabbi-akiva» := by decide
  unfold citation
  grind

end Talmud.WillowAttribution
