import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OmittedInstructions
open Catalog

/- SOURCE: Sanhedrin 29b:18–20.
MODELING: Distinguish Lakish's presumption of adulthood from the attempted extension to authorization. Treat knowledge of the disputed requirement as an explicit condition on the extension. -/

def ageRule (p : Person) (signed : Prop) (adult : Prop) := p=«rabbi-shimon-b-lakish» ∧ (signed → adult)

def extended (signed : Prop) (instructed : Prop) (expert : Prop) := expert ∧ signed → instructed

def attribution18 : List String := ["ההיא", "אודיתא", "דלא", "הוה", "כתוב", "בה", "אמר", "לנא", "כתבו", "וחתמו", "והבו", "ליה", "אביי", "ורבא", "דאמרי", "תרוייהו", "היינו", "דריש", "לקיש"]
def attribution20 : List String := ["מתקיף", "לה", "רב", "פפי", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "מי", "איכא", "מידי", "דאנן", "לא", "ידעינן", "וספרי", "דבי", "דינא", "ידעי"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution18.drop 12).take 1 = ["אביי"]) else
  if p = «rava» then decide ((attribution18.drop 13).take 1 = ["ורבא"]) else
  if p = «rav-pappi» then decide ((attribution20.drop 2).take 2 = ["רב", "פפי"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((attribution20.drop 5).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem limitsOfTheAnalogy (signed : Prop) (adult : Prop) (instructed : Prop) (expert : Prop) : (participant «abaye» = true ∧
     participant «rava» = true ∧
     participant «rav-pappi» = true ∧
     participant «rav-huna-b-r-yehoshua» = true) ∧
    (ageRule «rabbi-shimon-b-lakish» signed adult → extended signed instructed expert → signed → ¬instructed → adult ∧ ¬expert) := by
  refine ⟨by decide, ?_⟩
  unfold ageRule extended at *
  grind

theorem noAutomaticAuthority (signed : Prop) (adult : Prop) (expert : Prop) : (participant «abaye» = true ∧
     participant «rava» = true ∧
     participant «rav-pappi» = true ∧
     participant «rav-huna-b-r-yehoshua» = true) ∧
    (signed → adult → ¬expert → ageRule «rabbi-shimon-b-lakish» signed adult ∧ extended signed True expert ∧ extended signed False expert) := by
  refine ⟨by decide, ?_⟩
  unfold ageRule extended at *
  grind

end Talmud.OmittedInstructions
