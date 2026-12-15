import VerifiedTalmud.Catalog
/-! 21b:14–15. The first flag marks Rabbi Yehuda’s view, the second a verse in Deuteronomy. Rabbi Yehuda derives juxtapositions only in Deuteronomy, where this verse stands. The first flag marks one who teaches his son, the second that he teaches Torah. Such a man is as if he received it at Horeb. -/
namespace Talmud.TeachingASonAsIfFromHoreb
open Catalog

def paragraph14 : List String := ["וממאי", "דבאנוסת", "אביו", "כתיב", "דסמיך", "ליה", "ונתן", "האיש", "השוכב", "עמה", "וגו'"]
def paragraph15 : List String := ["אמרי", "אין", "במשנה", "תורה", "דריש", "והני", "סמוכין", "מבעי", "ליה", "לאידך", "דריב\"ל", "דאמר", "ריב\"ל", "כל", "המלמד", "לבנו", "תורה", "מעלה", "עליו", "הכתוב", "כאלו", "קבלה", "מהר", "חורב", "שנאמר", "(דברים", "ד,", "ט)", "והודעתם", "לבניך", "ולבני", "בניך", "וכתיב", "בתריה", "יום", "אשר", "עמדת", "לפני", "ה'", "אלהיך", "בחורב"]

def words : List String := paragraph14 ++ paragraph15
abbrev derivesJuxtaposition (yehudaView deuteronomy : Bool) : Bool := !yehudaView || deuteronomy
abbrev likeSinai (teachesSon torah : Bool) : Bool := teachesSon && torah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 23).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 4).take 6 = ["דסמיך", "ליה", "ונתן", "האיש", "השוכב", "עמה"]) ∧
    (derivesJuxtaposition true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 24).take 11 = ["כל", "המלמד", "לבנו", "תורה", "מעלה", "עליו", "הכתוב", "כאלו", "קבלה", "מהר", "חורב"]) ∧
    (likeSinai true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TeachingASonAsIfFromHoreb
