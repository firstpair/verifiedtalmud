import VerifiedTalmud.Catalog
/-! 17b:12–13. The flags mark a negative commandment and that it serves as warning for a court-imposed death. Such a lav carries no lashes. The flags mark that the verse speaks of going out and of carrying out. Rav Ashi: it says “let no man go out”, not “take out”, so it is not about carrying. -/
namespace Talmud.LeavingTheLimitIsNotCarrying
open Catalog

def paragraph12 : List String := ["רבי", "יונתן", "הכי", "קשיא", "ליה", "לאו", "שניתן", "לאזהרת", "מיתת", "ב\"ד", "וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "בית", "דין", "אין", "לוקין", "עליו"]
def paragraph13 : List String := ["אמר", "רב", "אשי", "מי", "כתיב", "אל", "יוציא", "(שמות", "טז,", "כט)", "אל", "יצא", "כתיב:"]

def words : List String := paragraph12 ++ paragraph13
abbrev lashes (lav forCourtDeath : Bool) : Bool := lav && !forCourtDeath
abbrev verseAbout (walking carrying : Bool) : Bool := walking && !carrying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 1 = ["יונתן"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 10 = ["וכל", "לאו", "שניתן", "לאזהרת", "מיתת", "בית", "דין", "אין", "לוקין", "עליו"]) ∧
    (lashes l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 7 = ["אמר", "רב", "אשי", "מי", "כתיב", "אל", "יוציא"]) ∧
    (verseAbout w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LeavingTheLimitIsNotCarrying
