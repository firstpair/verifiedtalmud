import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FlightCategories
open Catalog

/- SOURCE: Bava Metzia 39a:8.
MODELING: Compare Shmuel’s express captive case with Nahman’s extension. Among fugitives take only the two reasons discussed, tax and the contrasting serious accusation. -/

def explicitCase (p : Person) (captive : Prop) := p=«shmuel-(amora)» ∧ captive

def extensionCase (p : Person) (captive : Prop) (flight : Prop) (tax : Prop) := p=«rav-nachman-b-yaakov» ∧ (captive ∨ (flight ∧ ¬tax))

def attribution8 : List String := ["לאיתויי", "הא", "דאמר", "רב", "נחמן", "אמר", "שמואל", "שבוי", "שנשבה", "מורידין", "קרוב", "לנכסיו", "יצא", "לדעת", "אין", "מורידין", "קרוב", "לנכסיו", "ורב", "נחמן", "דידיה", "אמר", "בורח", "הרי", "הוא", "כשבוי", "בורח", "מחמת", "מאי", "אילימא", "מחמת", "כרגא", "היינו", "לדעת", "אלא", "בורח", "מחמת", "מרדין"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution8.drop 5).take 3 = ["אמר", "שמואל", "שבוי"]) else
  false

theorem addedClass (captive : Prop) (flight : Prop) (tax : Prop) : extensionCase «rav-nachman-b-yaakov» captive flight tax ∧ ¬explicitCase «shmuel-(amora)» captive ↔ ¬captive ∧ flight ∧ ¬tax := by
  unfold explicitCase extensionCase at *
  grind

theorem reasonInferred (captive : Prop) (flight : Prop) (tax : Prop) : (participant «shmuel-(amora)» = true) ∧
    (flight → (¬extensionCase «rav-nachman-b-yaakov» captive flight tax ↔ tax ∧ ¬captive)) := by
  refine ⟨by decide, ?_⟩
  unfold extensionCase at *
  grind

end Talmud.FlightCategories
