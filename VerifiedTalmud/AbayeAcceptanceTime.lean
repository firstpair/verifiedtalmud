import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AbayeAcceptanceTime
open Catalog

/- SOURCE: Shabbat 21b:2.
MODELING: Represent Abaye's actual later acceptance of the teaching under Yohanan's name and a counterfactual acceptance on first hearing. Use a fixed cutoff purely to test the distinction about early study. -/

def history (p : Person) (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) := p=abaye ∧ firstReport<accepted ∧ accepted≤reviewTime

def youth (firstReport : Nat) (accepted : Nat) (cutoff : Nat) := firstReport≤cutoff ∧ ¬accepted≤cutoff

def attribution2 : List String := ["אמרוה", "רבנן", "קמיה", "דאביי", "משמיה", "דר'", "ירמיה", "ולא", "קיבלה", "כי", "אתא", "רבין", "אמרוה", "רבנן", "קמיה", "דאביי", "משמיה", "דר'", "יוחנן", "וקיבלה", "אמר", "אי", "זכאי", "גמירתיה", "לשמעתיה", "מעיקרא", "והא", "גמרה", "נפקא", "מינה", "לגירסא", "דינקותא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 6).take 1 = ["ירמיה"]) else
  if p = «ravin» then decide ((attribution2.drop 11).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 18).take 1 = ["יוחנן"]) else
  false

theorem extraLearningInterval (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) : (participant «rabbi-yirmeyah» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (history abaye firstReport accepted reviewTime → reviewTime-firstReport=reviewTime-accepted+(accepted-firstReport) ∧ reviewTime-accepted<reviewTime-firstReport) := by
  refine ⟨by decide, ?_⟩
  unfold history at *
  grind

theorem learningWithoutEarlyLearning (firstReport : Nat) (accepted : Nat) (reviewTime : Nat) (cutoff : Nat) : (participant «rabbi-yirmeyah» = true ∧
     participant «ravin» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (history abaye firstReport accepted reviewTime → (youth firstReport accepted cutoff ↔ firstReport≤cutoff ∧ cutoff<accepted)) := by
  refine ⟨by decide, ?_⟩
  unfold history youth at *
  grind

end Talmud.AbayeAcceptanceTime
