import VerifiedTalmud.Catalog
/-! 36b:6–8. The flags mark that Shem’s court had already decreed and that the relation is harlotry. Judah’s “bring her out and let her be burned” shows Shem’s court already forbade harlotry, so it cannot be the new decree. The flags mark a gentile man and a Jewish woman. Torah law forbids a gentile with a Jewish woman, since she is drawn after him; the decree extended it to a Jew with a gentile woman. -/
namespace Talmud.JudahAndTheCourtOfShem
open Catalog

def paragraph6 : List String := ["ולר\"ש", "בן", "יוחי", "דאמר", "(דברים", "ז,", "ד)", "כי", "יסיר", "את", "בנך", "מאחרי", "לרבות", "כל", "המסירות", "מאי", "איכא", "למימר", "אלא", "דאורייתא", "אישות", "דרך", "חתנות", "ואתו", "אינהו", "גזור", "אפילו", "דרך", "זנות"]
def paragraph7 : List String := ["זנות", "נמי", "בבית", "דינו", "של", "שם", "גזרו", "דכתיב", "(בראשית", "לח,", "כד)", "ויאמר", "יהודה", "הוציאוה", "ותשרף"]
def paragraph8 : List String := ["אלא", "דאורייתא", "עובד", "כוכבים", "הבא", "על", "בת", "ישראל", "דמשכה", "בתריה", "אבל", "ישראל", "הבא", "על", "העובדת", "כוכבים", "לא", "ואתו", "אינהו", "גזור", "אפי'", "ישראל", "הבא", "על", "העובדת", "כוכבים"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev newDecree (alreadyByShem harlotry : Bool) : Bool := harlotry && !alreadyByShem
abbrev torahForbids (gentileMan jewishWoman : Bool) : Bool := gentileMan && jewishWoman

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ולר\"ש", "בן", "יוחי"]) else
  if p = «judah» then decide ((words.drop 40).take 3 = ["ויאמר", "יהודה", "הוציאוה"]) else
  if p = «shem» then decide ((words.drop 32).take 3 = ["דינו", "של", "שם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «judah» = true ∧
     inPassage «shem» = true ∧
     (words.drop 29).take 7 = ["זנות", "נמי", "בבית", "דינו", "של", "שם", "גזרו"]) ∧
    (newDecree true h = false ∧ newDecree false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «judah» = true ∧
     inPassage «shem» = true ∧
     (words.drop 46).take 8 = ["עובד", "כוכבים", "הבא", "על", "בת", "ישראל", "דמשכה", "בתריה"]) ∧
    (torahForbids true true = true ∧ torahForbids false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.JudahAndTheCourtOfShem
