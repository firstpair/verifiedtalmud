import VerifiedTalmud.Catalog

namespace Talmud.TwoPotentialClaims
open Catalog

/- SOURCE: Bava Metzia 9b:11–13.
MODELING: Rabbi Yehoshua ben Levi's account. Compare Rabbi Eliezer's permission to chain two potential acquisitions with the sages' single step in acquisition for another poor person. -/

def extended (p : Person) (poor : Prop) (canRenounce : Prop) (otherPoor : Prop) := p=Person.eliezer ∧ otherPoor ∧ (poor ∨ canRenounce)

def single (poor : Prop) (otherPoor : Prop) := otherPoor ∧ poor

theorem pointOfDispute (poor : Prop) (canRenounce : Prop) (otherPoor : Prop) : ¬(extended Person.eliezer poor canRenounce otherPoor ↔ single poor otherPoor) ↔ otherPoor ∧ ¬poor ∧ canRenounce := by
  unfold extended single at *
  grind

theorem sharedAcquisition (poor : Prop) (canRenounce : Prop) (otherPoor : Prop) : extended Person.eliezer poor canRenounce otherPoor → (single poor otherPoor ↔ poor) := by
  unfold extended single at *
  grind

end Talmud.TwoPotentialClaims
