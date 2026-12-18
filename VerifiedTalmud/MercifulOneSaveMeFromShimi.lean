import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:1–2. “I cut off the three shepherds in one month”: three shepherds, one month. The first flag marks that he heard Rav Pappa’s prayer, the second that he took silence upon himself. After both he asked no more. -/
namespace Talmud.MercifulOneSaveMeFromShimi
open Catalog

def paragraph1 : List String := ["אקרויה", "בחלמיה", "(זכריה", "יא,", "ח)", "ואכחיד", "את", "שלשת", "הרועים", "למחר", "כי", "הוו", "מיפטרי", "מיניה", "אמר", "להו", "ליזלו", "רבנן", "בשלמא:"]
def paragraph2 : List String := ["רב", "שימי", "בר", "אשי", "הוה", "שכיח", "קמיה", "דרב", "פפא", "הוה", "מקשי", "ליה", "טובא", "יומא", "חד", "חזייה", "דנפל", "על", "אפיה", "שמעיה", "דאמר", "רחמנא", "ליצלן", "מכיסופא", "דשימי", "קביל", "עליה", "שתיקותא", "ותו", "לא", "אקשי", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev cutOff (shepherds months : Nat) : Bool := decide (shepherds = 3 ∧ months = 1)
abbrev keepsAsking (heardPrayer resolvedSilence : Bool) : Bool := !(heardPrayer && resolvedSilence)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 26).take 2 = ["דרב", "פפא"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 20).take 1 = ["שימי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((paragraph1.drop 2).take 3 = ["(זכריה", "יא,", "ח)"]) else
  false

theorem textualCase  :
    (participant «zechariah» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 5).take 4 = ["ואכחיד", "את", "שלשת", "הרועים"]) ∧
    (cutOff 3 1 = true ∧ cutOff 2 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h s : Bool) :
    (participant «zechariah» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 44).take 7 = ["קביל", "עליה", "שתיקותא", "ותו", "לא", "אקשי", "ליה"]) ∧
    (keepsAsking h s = false ↔ h = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.MercifulOneSaveMeFromShimi
