import VerifiedTalmud.Catalog

namespace Talmud.ConsentException
open Catalog

/- SOURCE: Nedarim 36a:6–7.
MODELING: Yohanan exempts completion of purification from the knowledge requirement. Distinguish meeting that requirement from the underlying offering obligation. -/

def consentException (p : Person) (obligated : Prop) (completion : Prop) (aware : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (obligated ∧ (completion ∨ aware))

theorem criterion (obligated : Prop) (completion : Prop) : consentException «rabbi-yochanan-b-napacha» obligated completion False ↔ obligated ∧ completion := by
  unfold consentException at *
  grind

theorem consequence (obligated : Prop) (completion : Prop) : consentException «rabbi-yochanan-b-napacha» obligated completion True ∧ ¬consentException «rabbi-yochanan-b-napacha» obligated completion False ↔ obligated ∧ ¬completion := by
  unfold consentException at *
  grind

end Talmud.ConsentException
