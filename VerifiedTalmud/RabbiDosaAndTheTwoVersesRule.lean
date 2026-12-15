import VerifiedTalmud.Catalog
/-! 26a:13–14. For Rabbi Dosa the two verses are the removal of the ashes and the heifer whose neck is broken; two verses that come as one do not teach, while a single verse would. The first flag marks Rabbi Dosa’s view, the second that the wearer is an ordinary priest. For Rabbi Dosa they are fit for an ordinary priest; the Rabbis require them to be buried. -/
namespace Talmud.RabbiDosaAndTheTwoVersesRule
open Catalog

def paragraph13 : List String := ["הניחא", "לרבנן", "דאמרי", "מלמד", "שטעונין", "גניזה", "אלא", "לר'", "דוסא", "דפליג", "עלייהו", "דאמר", "אבל", "ראויין", "הן", "לכהן", "הדיוט", "ומאי", "והניחם", "שם", "שלא", "ישתמש", "בהם", "ביום", "כפורים", "אחר", "מאי", "איכא", "למימר"]
def paragraph14 : List String := ["משום", "דהוו", "תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph13 ++ paragraph14
abbrev teaches (verses : Nat) : Bool := decide (verses < 2)
abbrev usable (dosaView ordinaryPriest : Bool) : Bool := dosaView && ordinaryPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 8).take 1 = ["דוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 39).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (teaches 2 = false ∧ teaches 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d o : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 12).take 5 = ["אבל", "ראויין", "הן", "לכהן", "הדיוט"]) ∧
    (usable d o = true ↔ d = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.RabbiDosaAndTheTwoVersesRule
