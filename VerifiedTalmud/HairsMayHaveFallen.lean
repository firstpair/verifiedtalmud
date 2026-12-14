import VerifiedTalmud.Catalog
/-! 46a:20–21. The first flag marks that she was examined and no signs were found, the second that she is already past the age of twelve; then the halakha is concerned that the hairs fell out. The first flag marks betrothal before the age, the second intercourse after it; only that combination creates an uncertainty of Torah law, so the concern applies there and not when everything happened before the age. -/
namespace Talmud.HairsMayHaveFallen
open Catalog

def paragraph20 : List String := ["אמר", "רב", "דימי", "מנהרדעא", "הלכתא", "חוששין", "שמא", "נשרו"]
def paragraph21 : List String := ["והני", "מילי", "היכא", "דקדשה", "בתוך", "זמן", "ובעל", "לאחר", "זמן", "דאיכא", "ספיקא", "דאורייתא", "אבל", "מעיקרא", "לא"]

def words : List String := paragraph20 ++ paragraph21
abbrev concernedHairsFell (examinedNoSigns pastTwelve : Bool) := examinedNoSigns && pastTwelve
abbrev torahDoubt (betrothedBefore intercourseAfter : Bool) := betrothedBefore && intercourseAfter

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-of-nehardea» then decide ((words.drop 0).take 4 = ["אמר", "רב", "דימי", "מנהרדעא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 4).take 4 = ["הלכתא", "חוששין", "שמא", "נשרו"]) ∧
    (concernedHairsFell true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     (words.drop 10).take 7 = ["היכא", "דקדשה", "בתוך", "זמן", "ובעל", "לאחר", "זמן"]) ∧
    (torahDoubt true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HairsMayHaveFallen
