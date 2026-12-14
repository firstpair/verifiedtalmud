import VerifiedTalmud.Catalog
/-! 20b:16–18. A get on her own tablet is valid only if she transferred it to him; the first flag marks her tablet, the second the transfer. The documents were upheld because he transferred them; with a transfer (second flag) the writing is valid whoever owned the material. -/
namespace Talmud.TabletPresumedHersWithAGet
open Catalog

def paragraph16 : List String := ["בעי", "רמי", "בר", "חמא", "היו", "מוחזקין", "בטבלא", "שהיא", "שלה", "וגט", "כתוב", "עליה", "והרי", "היא", "יוצאה", "מתחת", "ידו", "מהו", "מי", "אמרינן", "אקנויי", "אקניתא", "ליה", "או", "דלמא", "(אשה)", "לא", "ידעה", "לאקנויי"]
def paragraph17 : List String := ["אמר", "אביי", "ת\"ש", "אף", "הוא", "העיד", "על", "כפר", "קטן", "שהיה", "בצד", "ירושלים", "והיה", "בו", "זקן", "אחד", "והיה", "מלוה", "לכל", "בני", "הכפר", "וכותב", "בכתב", "ידו", "ואחרים", "חותמים", "ובא", "מעשה", "לפני", "חכמים", "והכשירוהו", "ואמאי", "הא", "בעינא", "(ירמיהו", "לב,", "יא)", "ספר", "מקנה", "וליכא"]
def paragraph18 : List String := ["אלא", "לאו", "משום", "דאמרינן", "אקנויי", "מקנה", "להו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev validGet (onHerTablet transferred : Bool) := !onHerTablet || transferred

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  if p = «abaye» then decide ((words.drop 29).take 3 = ["אמר", "אביי", "ת\"ש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["אקנויי", "אקניתא", "ליה", "או", "דלמא"]) ∧
    (validGet true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 5 = ["משום", "דאמרינן", "אקנויי", "מקנה", "להו"]) ∧
    (validGet o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TabletPresumedHersWithAGet
