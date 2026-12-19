import VerifiedTalmud.Catalog
/-! 10b:1–2. The flag says whether a bird carries the voice. His daughter Gira sinned; he hinted by signs. -/
namespace Talmud.WhyNotWhisperToAntoninus
open Catalog

def paragraph1 : List String := ["ולימא", "ליה", "מימר", "[בהדיא]", "אמר", "שמעי", "(בי)", "חשובי", "רומי", "ומצערו", "ליה", "ולימא", "ליה", "בלחש", "משום", "דכתיב", "(קהלת", "י,", "כ)", "כי", "עוף", "השמים", "יוליך", "את", "הקול"]
def paragraph2 : List String := ["הוה", "ליה", "ההוא", "ברתא", "דשמה", "גירא", "קעבדה", "איסורא", "שדר", "ליה", "גרגירא", "שדר", "ליה", "כוסברתא", "שדר", "ליה", "כרתי", "שלח", "ליה", "חסא"]

def words : List String := paragraph1 ++ paragraph2
abbrev whisper3477 (birdCarries : Bool) : Bool := !birdCarries

theorem textualCase  :
    ((words.drop 11).take 5 = ["ולימא", "ליה", "בלחש", "משום", "דכתיב"]) ∧
    (whisper3477 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 8 = ["הוה", "ליה", "ההוא", "ברתא", "דשמה", "גירא", "קעבדה", "איסורא"]) ∧
    (whisper3477 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyNotWhisperToAntoninus
