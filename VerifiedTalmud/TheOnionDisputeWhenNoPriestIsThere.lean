import VerifiedTalmud.Catalog
/-! 39b:4–5. Take the large half as finer and the small whole onion as longer lasting. Both positions then pick the finer half with a priest present. Assume two alternatives with a unique finer one and a unique longer lasting one. The last flag records whether these coincide. -/
namespace Talmud.TheOnionDisputeWhenNoPriestIsThere
open Catalog

def paragraph4 : List String := ["א\"ר", "ירמיה", "בר", "אבא", "כתנאי", "תורמין", "בצל", "קטן", "שלם", "אבל", "לא", "חצי", "בצל", "גדול", "ר'", "יהודה", "אומר", "לא", "כי", "אלא", "חצי", "בצל", "גדול", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "חשוב", "עדיף", "ומר", "סבר", "שלם", "עדיף"]
def paragraph5 : List String := ["היכא", "דאיכא", "כהן", "כולי", "עלמא", "לא", "פליגי", "דחשוב", "עדיף", "כי", "פליגי", "דליכא", "כהן", "דתנן", "כל", "מקום", "שיש", "כהן", "תורם", "מן", "היפה", "וכל", "מקום", "שאין", "כהן", "תורם", "מן", "המתקיים", "ר'", "יהודה", "אומר", "אין", "תורם", "אלא", "מן", "היפה"]

def words : List String := paragraph4 ++ paragraph5
abbrev chooseFine78 (yehudah priest keepsBest : Bool) := yehudah || priest || keepsBest

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 1).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 9 = ["תורמין", "בצל", "קטן", "שלם", "אבל", "לא", "חצי", "בצל", "גדול"] ∧
     (words.drop 35).take 9 = ["היכא", "דאיכא", "כהן", "כולי", "עלמא", "לא", "פליגי", "דחשוב", "עדיף"]) ∧
    (chooseFine78 y true false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (p k : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 56).take 7 = ["וכל", "מקום", "שאין", "כהן", "תורם", "מן", "המתקיים"] ∧
     (words.drop 63).take 8 = ["ר'", "יהודה", "אומר", "אין", "תורם", "אלא", "מן", "היפה"]) ∧
    (chooseFine78 false p k ≠ chooseFine78 true p k ↔ p = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.TheOnionDisputeWhenNoPriestIsThere
