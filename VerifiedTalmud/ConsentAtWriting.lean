import VerifiedTalmud.Catalog

namespace Talmud.ConsentAtWriting
open Catalog

/- SOURCE: Kiddushin 9b:3–4.
MODELING: Compare Rava and Pappa on knowledge at writing. Hold delivery and agreement to betrothal fixed. Both tests require writing specifically for her. -/

def consentAtWriting (p : Person) (specific : Prop) (informed : Prop) :=
 (p=rava ∧ (specific)) ∨ (p=«rav-pappa» ∧ (specific ∧ informed))

theorem contrast (specific : Prop) (informed : Prop) : consentAtWriting rava specific informed ∧ ¬consentAtWriting «rav-pappa» specific informed ↔ specific ∧ ¬informed := by
  have ne : rava ≠ «rav-pappa» := by decide
  unfold consentAtWriting; grind

theorem intersection (specific : Prop) (informed : Prop) : (consentAtWriting rava specific informed ↔ consentAtWriting «rav-pappa» specific informed) ↔ ¬specific ∨ informed := by
  have ne : rava ≠ «rav-pappa» := by decide
  unfold consentAtWriting; grind

end Talmud.ConsentAtWriting
