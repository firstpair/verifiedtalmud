import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LaverAmbiguity
open Catalog

/- SOURCE: Zevachim 20a:4–5.
MODELING: Consider the two interpretations of no next-day washing from the unimmersed laver in the report through Rabbi Yohanan. Assume washing from it occurs exactly when needed and possible. -/

def observation (p : Person) (performed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬performed

def execution (needed : Prop) (usable : Prop) (performed : Prop) := performed ↔ needed ∧ usable

def attribution4 : List String := ["אמר", "לפניו", "ר'", "יצחק", "בר", "ביסנא", "רבי", "אתה", "אומר", "כן", "אלא", "הכי", "אמר", "ר'", "אסי", "אמר", "ר'", "יוחנן", "[משמיה", "דאילפא]", "כיור", "שלא", "שקעו", "מבערב", "מקדש", "ממנו", "לעבודת", "לילה", "ולמחר", "אינו", "מקדש"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-bisna» then decide ((attribution4.drop 2).take 4 = ["ר'", "יצחק", "בר", "ביסנא"]) else
  if p = «rabbi-assi» then decide ((attribution4.drop 13).take 2 = ["ר'", "אסי"]) else
  if p = «ilfa» then decide ((attribution4.drop 19).take 1 = ["דאילפא]"]) else
  false

theorem competingExplanations (needed : Prop) (usable : Prop) (performed : Prop) : (participant «rav-yitzhak-b-bisna» = true ∧
     participant «rabbi-assi» = true ∧
     participant «ilfa» = true) ∧
    (execution needed usable performed → (observation «rabbi-yochanan-b-napacha» performed ↔ ¬needed ∨ ¬usable)) := by
  refine ⟨by decide, ?_⟩
  unfold observation execution at *
  grind

theorem decisiveFurtherEvidence (needed : Prop) (usable : Prop) (performed : Prop) : (participant «rav-yitzhak-b-bisna» = true ∧
     participant «rabbi-assi» = true ∧
     participant «ilfa» = true) ∧
    (observation «rabbi-yochanan-b-napacha» performed → execution needed usable performed → needed → ¬usable ∧ execution False True performed ∧ execution True False performed) := by
  refine ⟨by decide, ?_⟩
  unfold observation execution at *
  grind

end Talmud.LaverAmbiguity
