import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HebronOutskirts
open Catalog

/- SOURCE: Makkot 10a:5.
MODELING: Model Abaye's distinction between the urban core and associated lands. The field and courtyards exhaust the modeled grant. Use town as the refuge designation. -/

def division (p : Person) (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) := p=abaye ∧ (calebGrant ↔ field ∨ courts) ∧ (refuge ↔ town)

def separate (town : Prop) (field : Prop) (courts : Prop) := ¬(town ∧ field) ∧ ¬(town ∧ courts)

def attribution5 : List String := ["וחברון", "עיר", "מקלט", "הוא", "והכתיב", "(שופטים", "א,", "כ)", "ויתנו", "לכלב", "את", "חברון", "כאשר", "דבר", "משה", "אמר", "אביי", "פרוודהא", "דכתיב", "(יהושע", "כא,", "יב)", "ואת", "שדה", "העיר", "ואת", "חצריה", "נתנו", "לכלב", "בן", "יפנה"]

def participant (p : Person) : Bool :=
  if p = «caleb» then decide ((attribution5.drop 28).take 3 = ["לכלב", "בן", "יפנה"]) else
  if p = «moses» then decide ((attribution5.drop 14).take 1 = ["משה"]) else
  false

theorem resolutionOfTheTension (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) : (participant «caleb» = true ∧
     participant «moses» = true) ∧
    (division abaye town field courts calebGrant refuge → (¬(calebGrant ∧ refuge) ↔ separate town field courts)) := by
  refine ⟨by decide, ?_⟩
  unfold division separate at *
  grind

theorem extentOfDesignation (town : Prop) (field : Prop) (courts : Prop) (calebGrant : Prop) (refuge : Prop) : (participant «caleb» = true ∧
     participant «moses» = true) ∧
    (division abaye town field courts calebGrant refuge → separate town field courts → town ∨ field ∨ courts → (¬calebGrant ↔ refuge)) := by
  refine ⟨by decide, ?_⟩
  unfold division separate at *
  grind

end Talmud.HebronOutskirts
