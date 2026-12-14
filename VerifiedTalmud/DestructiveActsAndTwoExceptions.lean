import VerifiedTalmud.Catalog
/-! 106a:2–5. The second flag marks wounding or kindling. The third selects the view the baraita follows. The Mishnah, which exempts every destructive act, is assigned to Rabbi Yehuda and the baraita to Rabbi Shimon. -/
namespace Talmud.DestructiveActsAndTwoExceptions
open Catalog

def paragraph2 : List String := ["וכל", "המקלקלין", "פטורין:", "תני", "ר'", "אבהו", "קמיה", "דר'", "יוחנן", "כל", "המקלקלין", "פטורין", "חוץ", "מחובל", "ומבעיר", "א\"ל", "פוק", "תני", "לברא", "חובל", "ומבעיר", "אינה", "משנה", "ואם", "ת\"ל", "משנה", "חובל", "בצריך", "לכלבו", "מבעיר", "בצריך", "לאפרו"]
def paragraph3 : List String := ["והאנן", "תנן", "כל", "המקלקלין", "פטורין", "מתניתין", "רבי", "יהודה", "ברייתא", "רבי", "שמעון", "מ\"ט", "דר'", "שמעון", "מדאיצטריך", "קרא", "למישרא", "מילה", "הא", "חובל", "בעלמא", "חייב"]
def paragraph4 : List String := ["ומדאסר", "רחמנא", "הבערה", "גבי", "בת", "כהן", "שמע", "מינה", "מבעיר", "בעלמא", "חייב"]
def paragraph5 : List String := ["ורבי", "יהודה", "התם", "מתקן", "הוא", "כדרב", "אשי", "דאמר", "רב", "אשי", "מה", "לי", "לתקן", "מילה", "מה", "לי", "לתקן", "כלי", "מה", "לי", "לבשל", "פתילה", "מה", "לי", "לבשל", "סמנין:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev liableOnShabbat (destructive woundOrBurn likeShimon : Bool) := !destructive || (woundOrBurn && likeShimon)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 2 = ["אבהו", "קמיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["יוחנן", "כל", "המקלקלין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 37).take 3 = ["מתניתין", "רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 40).take 3 = ["ברייתא", "רבי", "שמעון"]) else
  if p = «rav-ashi» then decide ((words.drop 72).take 3 = ["דאמר", "רב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["כל", "המקלקלין", "פטורין", "חוץ", "מחובל", "ומבעיר"]) ∧
    (liableOnShabbat true w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 37).take 6 = ["מתניתין", "רבי", "יהודה", "ברייתא", "רבי", "שמעון"]) ∧
    (liableOnShabbat true true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DestructiveActsAndTwoExceptions
