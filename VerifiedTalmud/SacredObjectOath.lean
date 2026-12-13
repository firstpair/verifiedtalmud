import VerifiedTalmud.Catalog

namespace Talmud.SacredObjectOath
open Catalog

/- SOURCE: Shevuot 38b:20–22.
MODELING: NameOnly denotes the special Name. Compare the stricter name test with Ashi’s answer retaining the object requirement while accepting appellations. -/

def strictCase (nameOnly : Prop) (holding : Prop) := nameOnly ∧ holding

def broad (p : Person) (nameOnly : Prop) (substitute : Prop) (holding : Prop) := p=«rav-ashi» ∧ (nameOnly ∨ substitute) ∧ holding

theorem newlyAdmitted (nameOnly : Prop) (substitute : Prop) (holding : Prop) : broad «rav-ashi» nameOnly substitute holding ∧ ¬strictCase nameOnly holding ↔ substitute ∧ ¬nameOnly ∧ holding := by
  unfold strictCase broad at *
  grind

theorem independentCondition (nameOnly : Prop) (substitute : Prop) (holding : Prop) : nameOnly ∨ substitute → (broad «rav-ashi» nameOnly substitute holding ↔ holding) := by
  unfold broad at *
  grind

end Talmud.SacredObjectOath
