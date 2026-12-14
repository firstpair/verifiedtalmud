import VerifiedTalmud.Catalog
/-! 58b:11–12. The first flag says she returned to her father’s house, the second that she remains attached to her husband. A woman who returned has been severed from him; the other is still bound to him. The first flag says the time of betrothal decides, the second that she matured while betrothed to him. Whether he may marry her depends on which time counts. Rabbi Ḥiyya bar Yosef is the catalog’s Rav Ḥiyya bar Yosef, whose Hebrew is רבי חייא בר יוסף. -/
namespace Talmud.MinorWhoMaturedUnderTheHighPriest
open Catalog

def paragraph11 : List String := ["וכי", "תימא", "הכא", "נמי", "יש", "לו", "להאכילה", "בחוזרת", "חוזרת", "פסקה", "מיניה", "וקרובה", "לבי", "נשא", "אבל", "הא", "אגידא", "ביה:"]
def paragraph12 : List String := ["נתארמלו", "או", "נתגרשו", "וכו':", "בעא", "מיניה", "רבי", "חייא", "בר", "יוסף", "משמואל", "כהן", "גדול", "שקדש", "את", "הקטנה", "ובגרה", "תחתיו"]

def words : List String := paragraph11 ++ paragraph12
abbrev bound (returnedToFather stillAttached : Bool) := stillAttached && !returnedToFather
abbrev permittedUnder (betrothalTimeCounts maturedUnderHim : Bool) := betrothalTimeCounts || !maturedUnderHim

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 22).take 6 = ["בעא", "מיניה", "רבי", "חייא", "בר", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 3 = ["משמואל", "כהן", "גדול"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 6 = ["חוזרת", "פסקה", "מיניה", "וקרובה", "לבי", "נשא"]) ∧
    (bound true s = false ∧ bound false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 7 = ["כהן", "גדול", "שקדש", "את", "הקטנה", "ובגרה", "תחתיו"]) ∧
    (permittedUnder b true = b ∧ permittedUnder b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MinorWhoMaturedUnderTheHighPriest
