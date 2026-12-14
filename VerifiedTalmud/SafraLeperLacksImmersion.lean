import VerifiedTalmud.Catalog
/-! 132b:13–14. He still lacks immersion. The first flag says he cut off the spot, the second that he immersed. With pure symptoms no immersion is needed, so cutting the spot would let him serve. The first flag says the symptom is impure, the second that he cut it off. -/
namespace Talmud.SafraLeperLacksImmersion
open Catalog

def paragraph13 : List String := ["אמר", "ליה", "רב", "ספרא", "לרבא", "ממאי", "דשבת", "חמירא", "דילמא", "צרעת", "חמירא", "שכן", "דוחה", "את", "העבודה", "ועבודה", "דוחה", "את", "השבת", "התם", "לאו", "משום", "דחמירא", "צרעת", "אלא", "משום", "דגברא", "הוא", "דלא", "חזי", "אמאי", "ויקוץ", "בהרתו", "ויעבוד", "מחוסר", "טבילה", "הוא"]
def paragraph14 : List String := ["תינח", "נגעים", "טמאים", "נגעים", "טהורים", "מאי", "איכא", "למימר"]

def words : List String := paragraph13 ++ paragraph14
abbrev mayServe (cutOff immersed : Bool) : Bool := cutOff && immersed
abbrev servesAfterCutting (impureSymptom cut : Bool) : Bool := cut && !impureSymptom

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 3 = ["רב", "ספרא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["לרבא", "ממאי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 6 = ["ויקוץ", "בהרתו", "ויעבוד", "מחוסר", "טבילה", "הוא"]) ∧
    (mayServe true false = false ∧ mayServe true true = true ∧ mayServe false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["נגעים", "טהורים", "מאי", "איכא", "למימר"]) ∧
    (servesAfterCutting false true = true ∧ servesAfterCutting true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SafraLeperLacksImmersion
