import VerifiedTalmud.Catalog
/-! 53a:12. She loses her sustenance whatever else is true of her marriage. Ravin bar Ḥanina has no catalog entry. Forgoing the ketuba is a favor to the husband; if she then loses sustenance he repays good with evil, and the verse condemns that. -/
namespace Talmud.ForgoingTheKetubahAndSustenance
open Catalog

def words : List String := ["יתיב", "רבין", "בר", "חנינא", "קמיה", "דרב", "חסדא", "ויתיב", "וקאמר", "משמיה", "דרבי", "אלעזר", "מוחלת", "כתובתה", "לבעלה", "אין", "לה", "מזונות", "אמר", "ליה", "אי", "לאו", "דקאמרת", "לי", "משמיה", "דגברא", "רבא", "הוה", "אמינא", "לך", "(משלי", "יז,", "יג)", "משיב", "רעה", "תחת", "טובה", "לא", "תמוש", "רעה", "מביתו"]

abbrev getsSustenance (married forgoes : Bool) := married && !forgoes
abbrev evilForGood (didFavor losesBenefit : Bool) := didFavor && losesBenefit

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["דרב", "חסדא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 6 = ["מוחלת", "כתובתה", "לבעלה", "אין", "לה", "מזונות"]) ∧
    (getsSustenance w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 8 = ["משיב", "רעה", "תחת", "טובה", "לא", "תמוש", "רעה", "מביתו"]) ∧
    (evilForGood f (!getsSustenance true true) = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ForgoingTheKetubahAndSustenance
