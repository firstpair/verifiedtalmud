import VerifiedTalmud.Catalog
/-! 96b:2–5. A true flag marks the place where the cooking occurred. The garment is laundered only where the blood fell. The same flag is read for the garment as the place of the blood. -/
namespace Talmud.ScouringWhereCooked
open Catalog

def paragraph2 : List String := ["רב", "יצחק", "בר", "יהודה", "הוה", "רגיל", "קמיה", "דרמי", "בר", "חמא", "שבקיה", "ואזיל", "לרב", "ששת", "יומא", "חד", "פגע", "ביה", "אמר", "ליה", "אלקפטא", "נקטן", "ריחא", "אתי", "לה", "ליד", "משום", "דאזלת", "לך", "לקמיה", "דרב", "ששת", "הוית", "לך", "כי", "רב", "ששת"]
def paragraph3 : List String := ["א\"ל", "לאו", "מש\"ה", "מר", "כי", "בעינא", "מילתא", "פשיט", "לי", "מסברא", "כי", "משכחנא", "מתניתא", "פרכא", "לה", "רב", "ששת", "כי", "בעינא", "מילתא", "מיניה", "פשיט", "לי", "ממתניתא", "דכי", "נמי", "משכחת", "מתניתא", "ופרכא", "מתניתא", "ומתניתא", "היא"]
def paragraph4 : List String := ["אמר", "ליה", "בעי", "מיני", "מילתא", "דאיפשיט", "לך", "כי", "מתניתא", "בעא", "מיניה", "בישל", "במקצת", "כלי", "טעון", "מריקה", "ושטיפה", "או", "אין", "טעון", "א\"ל", "אינו", "טעון", "מידי", "דהוה", "אהזאה"]
def paragraph5 : List String := ["והא", "לא", "תנא", "הכי", "א\"ל", "מסתברא", "כבגד", "מה", "בגד", "אינו", "טעון", "כיבוס", "אלא", "מקום", "הדם", "אף", "כלי", "אינו", "טעון", "מריקה", "ושטיפה", "אלא", "במקום", "בישול"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev needsScouring (cookedHere : Bool) := cookedHere

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 7).take 3 = ["דרמי", "בר", "חמא"]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 1 = ["ששת"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 80).take 9 = ["בישל", "במקצת", "כלי", "טעון", "מריקה", "ושטיפה", "או", "אין", "טעון"]) ∧
    (needsScouring c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 102).take 8 = ["מה", "בגד", "אינו", "טעון", "כיבוס", "אלא", "מקום", "הדם"]) ∧
    (needsScouring a = needsScouring b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ScouringWhereCooked
