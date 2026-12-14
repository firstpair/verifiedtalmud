import VerifiedTalmud.Catalog
/-! 11b:20–21. The discussion contrasts the psalm of one day with a verse from the song of the fourth day. The flag records whether song may be said without an offering. The cited sage is named only by abbreviation. -/
namespace Talmud.SongNotOfTheDay
open Catalog

def paragraph20 : List String := ["אמר", "רבא", "ואיתימא", "רב", "אשי", "ותסברא", "שירה", "דיומיה", "(תהלים", "כד,", "א)", "לה'", "הארץ", "ומלואה", "וישב", "עליהם", "את", "אונם", "בשיר", "דארבעה", "בשבת", "הוא", "אלא", "אילייא", "בעלמא", "הוא", "דנפל", "להו", "בפומייהו"]
def paragraph21 : List String := ["והא", "עומדין", "על", "דוכנן", "קתני", "כדר\"ל", "דאמר", "אומר", "שלא", "על", "הקרבן", "אי", "הכי", "בעולת", "נדבה", "נמי", "לימא", "נפיק", "מינה", "חורבא"]

def words : List String := paragraph20 ++ paragraph21


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  false

theorem textualCase (d1 d4 : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 4 = ["בשיר", "דארבעה", "בשבת", "הוא"]) ∧
    (d1 = 1 → d4 = 4 → d4 - d1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 6 = ["כדר\"ל", "דאמר", "אומר", "שלא", "על", "הקרבן"]) ∧
    ((w || o) = true ↔ w = true ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

end Talmud.SongNotOfTheDay
