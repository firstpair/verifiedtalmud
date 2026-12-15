import VerifiedTalmud.Catalog
/-! 5a:1. The first view exempts him, since he is always engaged in Torah. The flags mark a scholar and Abaye’s view. Even a Torah scholar must say one verse of mercy, such as “into Your hand I commit my spirit” (Psalms 31:6). -/
namespace Talmud.OneVerseOfMercyAtBedtime
open Catalog

def words : List String := ["אם", "תלמיד", "חכם", "הוא", "אין", "צריך", "אמר", "אביי", "אף", "תלמיד", "חכם", "מיבעי", "ליה", "למימר", "חד", "פסוקא", "דרחמי", "כגון", "(תהלים", "לא,", "ו)", "בידך", "אפקיד", "רוחי", "פדיתה", "אותי", "ה'", "אל", "אמת:"]

abbrev mustSayVerse (scholar abayeView : Bool) : Bool := !scholar || abayeView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 6).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["אם", "תלמיד", "חכם", "הוא", "אין", "צריך"]) ∧
    (mustSayVerse true false = false ∧ mustSayVerse false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 9 = ["אף", "תלמיד", "חכם", "מיבעי", "ליה", "למימר", "חד", "פסוקא", "דרחמי"]) ∧
    (mustSayVerse s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OneVerseOfMercyAtBedtime
