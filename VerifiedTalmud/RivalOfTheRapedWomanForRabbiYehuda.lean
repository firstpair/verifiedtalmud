import VerifiedTalmud.Catalog
/-! 10a:8–10. The first flag marks Rabbi Yehuda’s view, the second a woman raped by one’s father. Rabbi Yehuda forbids the woman raped by his father, so for him she is forbidden exactly when she was raped by the father. The first flag marks the woman herself being forbidden, the second her rival wife. Rav Ashi, answering Ravina, finds a case without a prohibitive marriage: since she is forbidden, her rival is forbidden too. Rav Kahana, addressed here, is left unnamed by convention. -/
namespace Talmud.RivalOfTheRapedWomanForRabbiYehuda
open Catalog

def paragraph8 : List String := ["אלא", "לאו", "אנוסת", "אביו", "וקתני", "מפני", "שהן", "נשואות", "לאחרים", "לאחרים", "אין", "לאחין", "לא", "מאן", "שמעת", "ליה", "דאית", "ליה", "האי", "סברא", "ר'", "יהודה", "דאסר", "באנוסת", "אביו", "משום", "הכי", "לא", "תני", "ליה"]
def paragraph9 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "לר'", "יהודה", "נמי", "משכחת", "לה", "דאי", "עבר", "ונסיב", "דאי", "לא", "קתני"]
def paragraph10 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "בלא", "דאי", "נמי", "משכחת", "לה", "יעקב", "אנס", "כלתו", "והוליד", "ממנה", "בן", "ומת", "[ראובן]", "בלא", "בנים", "ונפלה", "לה", "קמי", "ברה", "ומיגו", "דאיהי", "אסירה", "צרתה", "נמי", "אסירה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev forbiddenToHim (yehudaView rapedByFather : Bool) : Bool := yehudaView && rapedByFather
abbrev rivalForbidden (sheForbidden isRival : Bool) : Bool := sheForbidden && isRival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  if p = «ravina-(i)» then decide ((words.drop 31).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 1 = ["אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 3 = ["דאסר", "באנוסת", "אביו"]) ∧
    (forbiddenToHim true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 69).take 6 = ["ומיגו", "דאיהי", "אסירה", "צרתה", "נמי", "אסירה"]) ∧
    (rivalForbidden true true = true ∧ rivalForbidden false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RivalOfTheRapedWomanForRabbiYehuda
