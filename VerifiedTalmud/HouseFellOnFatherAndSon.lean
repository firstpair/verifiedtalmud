import VerifiedTalmud.Catalog
/-! 159b:1–4. Not. Fell. -/
namespace Talmud.HouseFellOnFatherAndSon
open Catalog

def paragraph1 : List String := ["אבל", "לענין", "דינא", "לא"]
def paragraph2 : List String := ["והתניא", "נפל", "הבית", "עליו", "ועל", "אביו", "עליו", "ועל", "מורישיו", "והיתה", "עליו", "כתובת", "אשה", "ובעל", "חוב", "יורשי", "האב", "אומרים", "הבן", "מת", "ראשון", "ואח\"כ", "מת", "האב", "ובעל", "חוב", "אומר", "האב", "מת", "ראשון", "ואחר", "כך", "מת", "הבן"]
def paragraph3 : List String := ["מאי", "לאו", "יורשי", "האב", "בני", "מורישיו", "אחי", "ואי", "סלקא", "דעתך", "לא", "מצי", "אמר", "מכח", "אבוה", "דאבא", "קאתינא", "דכי", "כתיב", "תחת", "אבותיך", "יהיו", "בניך", "בברכה", "כתיב", "כי", "מת", "הבן", "ואח\"כ", "מת", "האב", "מאי", "הוי", "נימא", "להו", "בע\"ח", "ירושת", "אבוהון", "קא", "שקילנא"]
def paragraph4 : List String := ["לא", "יורשי", "האב", "אחיו", "מורישיו", "אחי", "דאבוה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev disputed5530 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "לענין", "דינא", "לא"]) ∧
    (disputed5530 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["נפל", "הבית", "עליו", "ועל", "אביו"]) ∧
    (disputed5530 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseFellOnFatherAndSon
