import VerifiedTalmud.Catalog
/-! 16a:15–17. Outcomes: 0 nothing, 1 leprous marks, 2 the robe atones. The first flag marks slander that achieved its effect, the second that evil speech was spoken. Where it had no effect, the robe atones. When the slander achieved its effect, plagues come; otherwise the robe atones. -/
namespace Talmud.RobeOrPlaguesForEvilSpeech
open Catalog

def paragraph15 : List String := ["חושן", "מכפר", "על", "הדינין", "דכתיב", "(שמות", "כח,", "טו)", "ועשית", "חושן", "משפט", "אפוד", "מכפר", "על", "עבודה", "זרה", "דכתיב", "(הושע", "ג,", "ד)", "אין", "אפוד", "ותרפים", "מעיל", "מכפר", "על", "לשון", "הרע", "אמר", "הקב\"ה", "יבא", "דבר", "שבקול", "ויכפר", "על", "מעשה", "הקול"]
def paragraph16 : List String := ["ציץ", "מכפר", "על", "מעשה", "עזי", "פנים", "כתיב", "הכא", "(שמות", "כח,", "לח)", "והיה", "על", "מצח", "אהרן", "וכתיב", "התם", "(ירמיהו", "ג,", "ג)", "ומצח", "אשה", "זונה", "היה", "לך"]
def paragraph17 : List String := ["לא", "קשיא", "הא", "דאהנו", "מעשיו", "הא", "דלא", "אהנו", "מעשיו", "אי", "אהנו", "מעשיו", "אתו", "נגעים", "עליה", "אי", "לא", "אהנו", "מעשיו", "מעיל", "מכפר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev remedy (effective spoke : Bool) : Nat := if spoke then (if effective then 1 else 2) else 0

theorem textualCase  :
    ((words.drop 23).take 5 = ["מעיל", "מכפר", "על", "לשון", "הרע"]) ∧
    (remedy false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 71).take 6 = ["אי", "אהנו", "מעשיו", "אתו", "נגעים", "עליה"]) ∧
    (remedy true true = 1 ∧ remedy true true ≠ remedy false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RobeOrPlaguesForEvilSpeech
