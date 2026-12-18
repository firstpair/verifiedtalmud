import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SapConcession
open Catalog

/- SOURCE: Niddah 8b:6–8.
MODELING: Track the proposed concession for nonfruiting trees and the final refusal to concede. Rabbi Yohanan identifies the pro-sap sages there with Rabbi Eliezer. Their affirmative testimony is not automatically the opponents' testimony. -/

def broad (p : Person) (sapFruit : Prop) := p=Person.eliezer ∧ sapFruit

def concession (fruiting : Prop) (sapFruit : Prop) := (sapFruit ↔ ¬fruiting)

def refusal (sapFruit : Prop) := ¬sapFruit

def attribution7 : List String := ["מאן", "חכמים", "לאו", "רבנן", "דפליגי", "עליה", "דר\"א", "א\"ל", "ההוא", "סבא", "הכי", "א\"ר", "יוחנן", "מאן", "חכמים", "ר\"א", "דאמר", "קטפו", "זהו", "פריו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 11).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem proposedAgreement (fruiting : Prop) (sapFruit : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (broad Person.eliezer sapFruit → (concession fruiting sapFruit ↔ ¬fruiting)) := by
  refine ⟨by decide, ?_⟩
  unfold broad concession at *
  grind

theorem separatingTestimony (fruiting : Prop) (sapFruit : Prop) : (participant «rabbi-yochanan-b-napacha» = true) ∧
    (broad Person.eliezer sapFruit ∧ concession fruiting sapFruit ∧ ¬refusal sapFruit ↔ ¬fruiting ∧ sapFruit) := by
  refine ⟨by decide, ?_⟩
  unfold broad concession refusal at *
  grind

end Talmud.SapConcession
