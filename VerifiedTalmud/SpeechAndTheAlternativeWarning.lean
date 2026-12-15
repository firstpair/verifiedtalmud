import VerifiedTalmud.Catalog
/-! 63b:4–7. Limit the comparison to the first interpretation of the second clause of Exodus 23:13. Assign the explicit parallel to the individual inciter as in the objection and track the remaining need for this verse. -/
namespace Talmud.SpeechAndTheAlternativeWarning
open Catalog

def paragraph4 : List String := ["הנודר", "בשמו", "והמקיים", "בשמו", "הרי", "זה", "בל\"ת:", "הנודר", "בשמו", "והמקיים", "בשמו", "מנלן"]
def paragraph5 : List String := ["דתניא", "(שמות", "כג,", "יג)", "ושם", "אלהים", "אחרים", "לא", "תזכירו", "שלא", "יאמר", "אדם", "לחבירו", "שמור", "לי", "בצד", "עבודת", "כוכבים", "פלונית", "(שמות", "כג,", "יג)", "לא", "ישמע", "על", "פיך", "שלא", "ידור", "בשמו", "ולא", "יקיים", "בשמו", "ולא", "יגרום", "לאחרים", "שידרו", "בשמו", "ויקיימו", "בשמו"]
def paragraph6 : List String := ["דבר", "אחר", "לא", "ישמע", "על", "פיך", "אזהרה", "למסית", "ולמדיח"]
def paragraph7 : List String := ["מסית", "בהדיא", "כתיב", "ביה", "(דברים", "יג,", "יב)", "וכל", "ישראל", "ישמעו", "ויראו", "וגו'", "אלא", "אזהרה", "למדיח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev firstReading (vow oath cause : Bool) := vow || oath || cause
abbrev needed (explicitElsewhere : Bool) := !explicitElsewhere

theorem textualCase (v o c : Bool) :
    ((words.drop 38).take 13 = ["שלא", "ידור", "בשמו", "ולא", "יקיים", "בשמו", "ולא", "יגרום", "לאחרים", "שידרו", "בשמו", "ויקיימו", "בשמו"]) ∧
    (firstReading v o c ≠ (v || o) ↔ v = false ∧ o = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases o <;> cases c <;> decide

theorem consequence  :
    ((words.drop 57).take 3 = ["אזהרה", "למסית", "ולמדיח"] ∧
     (words.drop 60).take 4 = ["מסית", "בהדיא", "כתיב", "ביה"] ∧
     (words.drop 72).take 3 = ["אלא", "אזהרה", "למדיח"]) ∧
    (needed true = false ∧ needed false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeechAndTheAlternativeWarning
