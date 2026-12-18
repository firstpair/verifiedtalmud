import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.StationaryBoundary
open Catalog

/- SOURCE: Chullin 43b:11.
MODELING: Consider the three described responses one at a time. In Shmuel's report the unchanged region is the gullet itself, whereas the correction reported by Rav Pappi calls it the entrance. Do not extrapolate beyond each description. -/

def firstView (p : Person) (widens : Prop) (stable : Prop) (entrance : Prop) := p=«shmuel-(amora)» ∧ (widens → entrance) ∧ (stable → ¬entrance)

def correction (p : Person) (stable : Prop) (contracts : Prop) (entrance : Prop) := p=«rav-pappi» ∧ (stable → entrance) ∧ (contracts → ¬entrance)

def attribution11 : List String := ["הי", "ניהו", "תורבץ", "הוושט", "אמר", "מרי", "בר", "מר", "עוקבא", "אמר", "שמואל", "כל", "שחותכו", "ומרחיב", "זה", "הוא", "תורבץ", "הוושט", "חותכו", "ועומד", "במקומו", "זהו", "וושט", "עצמו", "אמר", "להו", "רב", "פפי", "מר", "לא", "אמר", "הכי", "ומנו", "רב", "ביבי", "בר", "אביי", "אלא", "כל", "שחותכו", "ועומד", "במקומו", "זה", "תורבץ", "הוושט", "אלא", "איזהו", "וושט", "עצמו", "כל", "שחותכו", "וכויץ", "יונה", "אמר", "זירא", "מבלעתא", "וכמה", "אמר", "רב", "אויא", "פחות", "משערתא", "ועדיף", "מחיטתא"]

def participant (p : Person) : Bool :=
  if p = «marei-b-mar» then decide ((attribution11.drop 5).take 4 = ["מרי", "בר", "מר", "עוקבא"]) else
  if p = «rav-bivi-b-abaye» then decide ((attribution11.drop 33).take 4 = ["רב", "ביבי", "בר", "אביי"]) else
  if p = «rabbi-yonah» then decide ((attribution11.drop 52).take 1 = ["יונה"]) else
  if p = «rav-zera» then decide ((attribution11.drop 54).take 1 = ["זירא"]) else
  if p = «rav-avya» then decide ((attribution11.drop 58).take 2 = ["רב", "אויא"]) else
  false

theorem conflictingMidpoint (widens : Prop) (stable : Prop) (contracts : Prop) (entrance : Prop) : (participant «marei-b-mar» = true ∧
     participant «rav-bivi-b-abaye» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-avya» = true) ∧
    (stable → ¬(firstView «shmuel-(amora)» widens stable entrance ∧ correction «rav-pappi» stable contracts entrance)) := by
  refine ⟨by decide, ?_⟩
  unfold firstView correction at *
  grind

theorem remainingConstraints (widens : Prop) (stable : Prop) (contracts : Prop) (entrance : Prop) : (participant «marei-b-mar» = true ∧
     participant «rav-bivi-b-abaye» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-avya» = true) ∧
    (¬stable → (firstView «shmuel-(amora)» widens stable entrance ∧ correction «rav-pappi» stable contracts entrance ↔ (widens → entrance) ∧ (contracts → ¬entrance))) := by
  refine ⟨by decide, ?_⟩
  unfold firstView correction at *
  grind

end Talmud.StationaryBoundary
