import VerifiedTalmud.Catalog
/-! 89b:5–7. The flags mark that she was only betrothed to the second man and that her husband came back. Then she may return to him. Rav Kahana, who raises this to Rav Pappa, is left unnamed (plain Rav Kahana). The flags mark that she married the second man and that marrying him was a forbidden act. The Sages penalized her only with both; a mere betrothal did no forbidden act. -/
namespace Talmud.BetrothedNotMarriedMayReturn
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "כהנא", "לרב", "פפא", "ואת", "לא", "תסברא", "והתנן", "נתקדשה", "ואח\"כ", "בא", "בעלה", "מותרת", "לחזור", "לאו", "משום", "דאמרי'", "על", "תנאי", "קדיש"]
def paragraph6 : List String := ["שאני", "התם", "דאתי", "בעל", "וקא", "מערער"]
def paragraph7 : List String := ["אי", "הכי", "נישאת", "נמי", "נישאת", "דעבדה", "איסורא", "קנסוה", "רבנן", "נתקדשה", "דלא", "עבדה", "איסורא", "לא", "קנסוה", "רבנן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayReturn (onlyBetrothed husbandReturned : Bool) : Bool := onlyBetrothed && husbandReturned
abbrev penalized (married actedForbidden : Bool) : Bool := married && actedForbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 1 = ["פפא"]) else
  false

theorem textualCase (b h : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 6 = ["נתקדשה", "ואח\"כ", "בא", "בעלה", "מותרת", "לחזור"]) ∧
    (mayReturn b h = true ↔ b = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 31).take 5 = ["נישאת", "דעבדה", "איסורא", "קנסוה", "רבנן"]) ∧
    (penalized m f = true ↔ m = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.BetrothedNotMarriedMayReturn
