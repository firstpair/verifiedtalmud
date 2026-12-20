import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:3–4, 30b:8. Contrast the initial argument about ordinary food with Rav Mari son of Rav Kahana’s argument about dough awaiting separation. Moving the same disputed premise from one test to the other gives the same predicted risk. The third interpretation keeps both transmission routes closed. The middle piece still becomes impure, making permission to cause that result decisive. -/
namespace Talmud.ThreeExplanationsOfTheDoughDispute
open Catalog

def paragraph3 : List String := ["סברוה", "אידי", "ואידי", "בעיסה", "ראשונה", "וחולין", "הטבולין", "לחלה", "לא", "כחלה", "דמו"]
def paragraph4 : List String := ["מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "אין", "שני", "עושה", "שלישי", "בחולין"]
def paragraph8 : List String := ["מ\"ס", "מותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "ומר", "סבר", "אסור", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל"]
def context30bp6 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "דכולי", "עלמא", "אין", "שני", "עושה", "שלישי", "בחולין", "והכא", "בחולין", "הטבולין", "לחלה", "קמיפלגי", "מר", "סבר", "כחלה", "דמו", "ומר", "סבר", "לא", "כחלה", "דמו"]
def context30bp5 : List String := ["ומר", "סבר", "שני", "עושה", "שלישי", "בחולין"]
def context30bp7 : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "חולין", "הטבולין", "לחלה", "לא", "כחלה", "דמו", "ואין", "שני", "עושה", "שלישי", "בחולין", "והכא", "במותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "קמיפלגי"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph8

def riskToBatch (ordinaryThird likeHalla : Bool) := ordinaryThird || likeHalla
def mayConnect (ordinaryThird likeHalla tolerate : Bool) :=
  !(riskToBatch ordinaryThird likeHalla) && tolerate

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((context30bp6.drop 0).take 6 = ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem differentCauses (d : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (context30bp5.drop 0).take 6 = ["ומר", "סבר", "שני", "עושה", "שלישי", "בחולין"] ∧
     (words.drop 5).take 6 = ["וחולין", "הטבולין", "לחלה", "לא", "כחלה", "דמו"] ∧
     (words.drop 17).take 5 = ["אין", "שני", "עושה", "שלישי", "בחולין"]) ∧
    (riskToBatch d false = riskToBatch false d ∧ riskToBatch d false ≠ riskToBatch (!d) false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem middlePiece (t h : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (context30bp7.drop 10).take 5 = ["ואין", "שני", "עושה", "שלישי", "בחולין"] ∧
     (context30bp7.drop 16).take 7 = ["במותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל", "קמיפלגי"] ∧
     (words.drop 23).take 6 = ["מותר", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל"] ∧
     (words.drop 31).take 6 = ["אסור", "לגרום", "טומאה", "לחולין", "שבארץ", "ישראל"]) ∧
    (mayConnect t h true ≠ mayConnect t h false ↔ t = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

end Talmud.ThreeExplanationsOfTheDoughDispute
