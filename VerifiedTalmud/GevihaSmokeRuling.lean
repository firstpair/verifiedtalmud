import VerifiedTalmud.Catalog
/-! 23a:4. The flags record skilled craft and extinguishing. This models Ameimar’s objection, which Rav Ashi answers by comparison to meat on coals. Both grounds raised by Ameimar must be absent. -/
namespace Talmud.GevihaSmokeRuling
open Catalog

def words : List String := ["דרש", "רב", "גביהא", "מבי", "כתיל", "אפתחא", "דבי", "ריש", "גלותא", "קטורא", "שרי", "א\"ל", "אמימר", "מאי", "קטורא", "אי", "קטורא", "בידי", "מעשה", "אומן", "הוא", "ואי", "לעשן", "אסור", "דהא", "קא", "מכבה", "אמר", "ליה", "רב", "אשי", "לעולם", "לעשן", "מידי", "דהוה", "אבשרא", "אגומרי"]

abbrev allowed (craft extinguishes : Bool) := !craft && !extinguishes

def inPassage (p : Person) : Bool :=
  if p = «rav-geviha-of-bei-katil» then decide ((words.drop 2).take 3 = ["גביהא", "מבי", "כתיל"]) else
  if p = «amemar» then decide ((words.drop 12).take 1 = ["אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 1 = ["אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-geviha-of-bei-katil» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 6 = ["אי", "קטורא", "בידי", "מעשה", "אומן", "הוא"]) ∧
    (allowed true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rav-geviha-of-bei-katil» = true ∧
     inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 6 = ["ואי", "לעשן", "אסור", "דהא", "קא", "מכבה"]) ∧
    (allowed c e = true ↔ c = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.GevihaSmokeRuling
