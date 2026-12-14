import VerifiedTalmud.Catalog
/-! 77a:14–15. The flags mark birth from a man unfit for the priesthood and a time when she was fit. Rav Yehuda reads the definition as one born of a disqualified priest. Rabba says the baraita speaks of a ḥalala who never had a moment of fitness; one who was once fit is not the ḥalala described. Rav Yitzḥak bar Avin, who gives a further reading in the same paragraph, is not named because the catalog has only a Rabbi Yitzḥak bar Avin. -/
namespace Talmud.HalalaWithoutAMomentOfFitness
open Catalog

def paragraph14 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "איזו", "היא", "חללה", "כל", "שנולדה", "מן", "פסול", "כהונה", "נולדה", "אין", "לא", "נולדה", "לא", "הרי", "אלמנה", "וגרושה", "זונה", "דלא", "נולדה", "וקא", "הויא", "חללה"]
def paragraph15 : List String := ["אמר", "רבה", "ה\"ק", "איזו", "חללה", "מוזכרת", "שלא", "היה", "לה", "שעת", "הכושר", "כלל", "כל", "שנולדה", "מן", "פסול", "כהונה", "מאי", "מוזכרת", "אמר", "רב", "יצחק", "בר", "אבין", "ה\"ק", "איזו", "היא", "חללה", "שעיקרה", "מדברי", "תורה", "ואין", "צריכין", "לפרש", "מדברי", "סופרים", "כל", "שנולדה", "מן", "פסולי", "כהונה"]

def words : List String := paragraph14 ++ paragraph15
abbrev halalaFromBirth (bornOfUnfitPriest everFit : Bool) := bornOfUnfitPriest && !everFit

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 27).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 5 = ["כל", "שנולדה", "מן", "פסול", "כהונה"]) ∧
    (halalaFromBirth true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 33).take 6 = ["שלא", "היה", "לה", "שעת", "הכושר", "כלל"]) ∧
    (halalaFromBirth b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HalalaWithoutAMomentOfFitness
