import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WatercourseDivision
open Catalog

/- SOURCE: Bava Kamma 61a:15–16.
MODELING: For the field boundary compare Shmuel's inclusion of pooled rain with Johanan's distribution channel, retaining the explicit all-the-more-so extension. -/

def broader (p : Person) (pooling : Prop) (channel : Prop) := p=«shmuel-(amora)» ∧ (pooling ∨ channel)

def narrower (p : Person) (channel : Prop) := p=«rabbi-yochanan-b-napacha» ∧ channel

def attribution15 : List String := ["מאי", "שלולית", "אמר", "רב", "יהודה", "אמר", "שמואל", "מקום", "שמי", "גשמים", "שוללין", "שם", "רב", "ביבי", "א\"ר", "יוחנן", "אמת", "המים", "שמחלקת", "שלל", "לאגפיה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 3).take 2 = ["רב", "יהודה"]) else
  if p = «rav-bivi» then decide ((attribution15.drop 12).take 2 = ["רב", "ביבי"]) else
  false

theorem criticalSite (pooling : Prop) (channel : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-bivi» = true) ∧
    (broader «shmuel-(amora)» pooling channel ∧ ¬narrower «rabbi-yochanan-b-napacha» channel ↔ pooling ∧ ¬channel) := by
  refine ⟨by decide, ?_⟩
  unfold broader narrower at *
  grind

theorem reclassification (pooling : Prop) (channel : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-bivi» = true) ∧
    (broader «shmuel-(amora)» pooling channel → (¬narrower «rabbi-yochanan-b-napacha» channel ↔ (narrower «rabbi-yochanan-b-napacha» True ∧ ¬channel))) := by
  refine ⟨by decide, ?_⟩
  unfold broader narrower at *
  grind

end Talmud.WatercourseDivision
