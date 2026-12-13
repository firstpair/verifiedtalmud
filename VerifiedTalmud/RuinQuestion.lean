import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 90a:2-7. Bivi bar Abaye distinguishes his ruin from Rami bar Ḥama’s portico by potential habitation.
MODEL: Assume the portico’s present and potential nonresidence. Test the two conditional explanations for extending this result to an unoccupied ruin, leaving both dilemmas open.
-/
namespace Talmud.RuinQuestion
open Catalog

def extendsTo (asker : Person) (potential : Bool) :=
  asker=«rami-b-hama» ∨ (asker=«rav-bivi-b-abaye» ∧ potential=false)

theorem porticoInsufficient :
    ¬∃ f : Prop → Prop, ∀ p, extendsTo «rav-bivi-b-abaye» p ↔ f (extendsTo «rami-b-hama» p) := by
  rintro ⟨f,h⟩; have a:=h false; have b:=h true; simp [extendsTo,«rami-b-hama»,«rav-bivi-b-abaye»] at a b; grind

theorem distinction (p : Bool) :
    ¬(extendsTo «rami-b-hama» p ↔ extendsTo «rav-bivi-b-abaye» p) ↔ p=true := by
  cases p <;> simp [extendsTo,«rami-b-hama»,«rav-bivi-b-abaye»]

end Talmud.RuinQuestion
