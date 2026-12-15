import VerifiedTalmud.Catalog
/-! 27b:7–9. The flags mark that there is a hole and that it is beside a named letter. Only both make a clear-cut mark; a hole alone does not. The flags mark that he had a sign and that he had visual recognition. Either would do, and he did not know which one they relied on. -/
namespace Talmud.HoleBesideALetterAndRabbaBarBarHanasGet
open Catalog

def paragraph7 : List String := ["רב", "אשי", "אמר", "כגון", "דקאמר", "נקב", "יש", "בו", "בצד", "אות", "פלונית", "דהוה", "ליה", "סימן", "מובהק", "ודוקא", "בצד", "אות", "פלונית", "דהוה", "ליה", "סימן", "מובהק", "אבל", "נקב", "בעלמא", "לא"]
def paragraph8 : List String := ["מספקא", "ליה", "סימנין", "אי", "דאורייתא", "אי", "דרבנן"]
def paragraph9 : List String := ["רבה", "בר", "בר", "חנה", "אירכס", "ליה", "גיטא", "בי", "מדרשא", "אמר", "אי", "סימנא", "אית", "לי", "בגויה", "אי", "טביעות", "עינא", "אית", "לי", "בגויה", "אהדרוה", "ניהליה", "אמר", "לא", "ידענא", "אי", "משום", "סימנא", "אהדרוה", "וקסברי", "סימנים", "דאורייתא", "אי", "משום", "טביעות", "עינא", "ודוקא", "צורבא", "מדרבנן", "אבל", "אינש", "בעלמא", "לא:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev clearMark (hole besideLetter : Bool) : Bool := hole && besideLetter
abbrev returnedToHim (sign recognition : Bool) : Bool := sign || recognition

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 34).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 5).take 6 = ["נקב", "יש", "בו", "בצד", "אות", "פלונית"]) ∧
    (clearMark h l = true ↔ h = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 44).take 5 = ["אי", "סימנא", "אית", "לי", "בגויה"]) ∧
    (returnedToHim s r = true ↔ s = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.HoleBesideALetterAndRabbaBarBarHanasGet
