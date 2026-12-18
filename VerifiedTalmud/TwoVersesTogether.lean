import VerifiedTalmud.Catalog
/-! 26a:10–12. Count the verses. The ash removal and the priestly garments. -/
namespace Talmud.TwoVersesTogether
open Catalog

def paragraph10 : List String := ["למימרא", "דכל", "היכא", "דנעשית", "מצותו", "אין", "בו", "משום", "מעילה", "והרי", "תרומת", "הדשן", "דנעשית", "מצותה", "ויש", "בה", "משום", "מעילה", "דכתיב", "(ויקרא", "ו,", "ג)", "ושמו", "אצל", "המזבח", "שלא", "יפזר", "ושמו", "שלא", "יהנה"]
def paragraph11 : List String := ["משום", "דהוו", "תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph12 : List String := ["תרומת", "הדשן", "הא", "דאמרן", "בגדי", "כהונה", "דכתיב", "(ויקרא", "טז,", "כג)", "והניחם", "שם", "מלמד", "שטעונין", "גניזה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev teaches2326 (verses : Nat) := verses < 2

theorem textualCase  :
    ((words.drop 40).take 7 = ["וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (teaches2326 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 4 = ["שני", "כתובין", "הבאין", "כאחד"]) ∧
    (teaches2326 1 = true ∧ teaches2326 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesTogether
