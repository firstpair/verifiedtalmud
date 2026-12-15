import VerifiedTalmud.Catalog
/-! 9b:1–2. The first flag marks that its atonement is written in the verse, the second that the comparison only reveals what it atones for. Both hold, so the derivation stands. The flags mark awareness of the sin before and after. Like the New Moon goats, the Festival goats atone only where there was awareness neither at the start nor at the end. -/
namespace Talmud.FestivalGoatsLikeNewMoonGoats
open Catalog

def paragraph1 : List String := ["הא", "גמרינן", "ר\"ח", "מדיוה\"כ", "ולא", "פרכינן", "התם", "כפרה", "מיכתב", "כתיבא", "גלויי", "מילתא", "בעלמא", "הוא", "אבל", "הכא", "איכא", "למימר", "כולה", "מילתא", "לא", "גמרינן"]
def paragraph2 : List String := ["אלא", "כדא\"ר", "חמא", "בר'", "חנינא", "שעיר", "ושעיר", "ה\"נ", "שעיר", "ושעיר", "ואיתקוש", "שעירי", "רגלים", "לשעירי", "ראשי", "חדשים", "מה", "שעירי", "ראשי", "חדשים", "אינן", "מכפרין", "אלא", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף", "אף", "שעירי", "הרגלים", "אינן", "מכפרין", "אלא", "על", "שאין", "בה", "ידיעה", "לא", "בתחלה", "ולא", "בסוף:"]

def words : List String := paragraph1 ++ paragraph2
abbrev atones (awareBefore awareAfter : Bool) : Bool := !awareBefore && !awareAfter
abbrev derived (writtenInVerse : Bool) (onlyRevealing : Bool) : Bool := writtenInVerse && onlyRevealing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 24).take 3 = ["חמא", "בר'", "חנינא"]) else
  false

theorem textualCase (w r : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 10).take 4 = ["גלויי", "מילתא", "בעלמא", "הוא"]) ∧
    (derived w r = true ↔ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

theorem consequence (b a : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 30).take 8 = ["שעיר", "ושעיר", "ואיתקוש", "שעירי", "רגלים", "לשעירי", "ראשי", "חדשים"]) ∧
    (atones b a = true ↔ b = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.FestivalGoatsLikeNewMoonGoats
