import VerifiedTalmud.Catalog
/-! 51a:21–22. The first flag marks the hands lifted, the second holiness. The Babylonian Talmud entry rabbi-hanina-b-pappa is used for חיננא בר פפא. The first flag marks a ruling that it may; the second marks that the early Sages left the question unresolved, so Rav Ashi rules stringently. -/
namespace Talmud.LeftHandAssistingTheCupOfBlessing
open Catalog

def paragraph21 : List String := ["נוטלו", "בשתי", "ידיו", "א\"ר", "חיננא", "בר", "פפא", "מאי", "קראה", "(תהלים", "קלד,", "ב)", "שאו", "ידיכם", "קדש", "וברכו", "את", "ה'"]
def paragraph22 : List String := ["ונותנו", "לימין", "א\"ר", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "ראשונים", "שאלו", "שמאל", "מהו", "שתסייע", "לימין", "אמר", "רב", "אשי", "הואיל", "וראשונים", "איבעיא", "להו", "ולא", "איפשט", "להו"]

def words : List String := paragraph21 ++ paragraph22
abbrev twoHands (lifted inHoliness : Bool) := lifted && inHoliness
abbrev leftMayHelp (resolvedPermitted unresolved : Bool) := resolvedPermitted && !unresolved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 4).take 4 = ["חיננא", "בר", "פפא", "מאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 21).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 3 = ["ר'", "יוחנן", "ראשונים"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 4 = ["אמר", "רב", "אשי", "הואיל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 4 = ["שאו", "ידיכם", "קדש", "וברכו"]) ∧
    (twoHands true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 4 = ["שמאל", "מהו", "שתסייע", "לימין"]) ∧
    (leftMayHelp r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LeftHandAssistingTheCupOfBlessing
