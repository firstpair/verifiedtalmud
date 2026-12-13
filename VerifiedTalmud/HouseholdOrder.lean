import VerifiedTalmud.Catalog

namespace Talmud.HouseholdOrder
open Catalog

/- SOURCE: Bava Batra 147a:8–9.
MODELING: Test the two cited household precedents as alternative support for oral instructions, conditional on accepting the respective analogy. Isaiah speaks to Hezekiah, while Ahitophel gives his own directions. -/

def precedent (speaker subject : Person) (prophecy counsel : Prop) :=
 (speaker=«isaiah» ∧ subject=«hezekiah» ∧ prophecy) ∨ (speaker=«achitofel» ∧ subject=«achitofel» ∧ counsel)

theorem remaining (p c : Prop) (h : ¬p) : (precedent «isaiah» «hezekiah» p c ∨ precedent «achitofel» «achitofel» p c) ↔ c := by
  unfold precedent at *
  grind

theorem distinct (p c : Prop) : ¬precedent «isaiah» «isaiah» p c := by
  have h : «isaiah» ≠ «hezekiah» := by decide
  have k : «isaiah» ≠ «achitofel» := by decide
  simp [precedent,h,k]

end Talmud.HouseholdOrder
