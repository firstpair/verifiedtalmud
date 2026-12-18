import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.IndependentAnalogies
open Catalog

/- SOURCE: Keritot 5a:14–17.
MODELING: Formalize only dependence on verbal analogy of the two fundamental teachings cited. First and second denote retention of each teaching with its presented derivation. -/

def ab (p : Person) (first : Prop) (analogy : Prop) := p=abaye ∧ (first → analogy)

def ashi (p : Person) (second : Prop) (analogy : Prop) := p=«rav-ashi» ∧ (second → analogy)

def attribution15 : List String := ["דאמר", "רבא", "אמר", "לי", "ר'", "יצחק", "בר", "אבדימי", "אתיא", "הנה", "הנה", "לאיסורא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution15.drop 1).take 1 = ["רבא"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((attribution15.drop 4).take 4 = ["ר'", "יצחק", "בר", "אבדימי"]) else
  false

theorem eitherExampleSuffices (first : Prop) (second : Prop) (analogy : Prop) : (participant «rava» = true ∧
     participant «rav-yitzhak-b-avudimi» = true) ∧
    (ab abaye first analogy → ashi «rav-ashi» second analogy → (first ∨ second) → analogy) := by
  refine ⟨by decide, ?_⟩
  unfold ab ashi at *
  grind

theorem noInferenceBetweenExamples (analogy : Prop) : (participant «rava» = true ∧
     participant «rav-yitzhak-b-avudimi» = true) ∧
    (analogy → ab abaye True analogy ∧ ashi «rav-ashi» False analogy ∧ ab abaye False analogy ∧ ashi «rav-ashi» True analogy) := by
  refine ⟨by decide, ?_⟩
  unfold ab ashi at *
  grind

end Talmud.IndependentAnalogies
