import VerifiedTalmud.Catalog
/-! 68a:4–6. The flags mark an adult and a consummated union; the Rabbis treat the boy’s union like betrothal. The flags mark a boy of nine years and a day and one of the unfit lineages listed in the baraita. -/
namespace Talmud.NineYearOldYavamAndTeruma
open Catalog

def paragraph4 : List String := ["אמר", "אביי", "הכא", "ביבם", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "עסקינן", "דמדאורייתא", "קניא", "ליה", "סד\"א", "הואיל", "ומדאורייתא", "קניא", "ליה", "וביאתו", "ביאה", "אימא", "לוכיל", "קמ\"ל", "עשו", "ביאת", "בן", "ט'", "שנים", "ויום", "אחד", "כמאמר", "בגדול"]
def paragraph5 : List String := ["א\"ל", "רבא", "אי", "הכי", "סיפא", "דקתני", "ספק", "בן", "ט'", "שנים", "ויום", "אחד", "ספק", "שאינו", "השתא", "ודאי", "בן", "ט'", "לא", "מאכיל", "ספק", "מיבעיא"]
def paragraph6 : List String := ["אלא", "אמר", "רבא", "בבן", "תשע", "שנים", "ויום", "אחד", "דהנך", "פסולים", "קתני", "דפסלי", "בביאתן", "וכדתניא", "בן", "תשע", "שנים", "ויום", "אחד", "גר", "עמוני", "ומואבי", "מצרי", "ואדומי", "כותי", "נתין", "חלל", "וממזר", "שבאו", "על", "כהנת", "לויה", "וישראלית", "פסלוה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev enablesTeruma (adult consummated : Bool) : Bool := adult && consummated
abbrev disqualifies (ninePlus unfitLineage : Bool) : Bool := ninePlus && unfitLineage

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 36).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["הכא", "ביבם", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "עסקינן"]) ∧
    (enablesTeruma false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 60).take 10 = ["בבן", "תשע", "שנים", "ויום", "אחד", "דהנך", "פסולים", "קתני", "דפסלי", "בביאתן"]) ∧
    (disqualifies true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.NineYearOldYavamAndTeruma
