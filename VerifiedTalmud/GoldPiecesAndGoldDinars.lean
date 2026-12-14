import VerifiedTalmud.Catalog
/-! 67a:7–8. The first flag marks coined dinars, the second a place where people do not exchange them. Uncoined gold is always like utensils. As money, unless people there do not exchange them; then they are appraised. Rav Ashi reads the gold as granules. -/
namespace Talmud.GoldPiecesAndGoldDinars
open Catalog

def paragraph7 : List String := ["איבעית", "אימא", "כולה", "רשב\"ג", "היא", "וחסורי", "מיחסרא", "והכי", "קתני", "זהב", "הרי", "הוא", "ככלים", "דינרי", "זהב", "הרי", "הן", "ככספים", "בד\"א", "במקום", "שנהגו", "לפורטן", "אבל", "במקום", "שנהגו", "שלא", "לפורטן", "שמין", "אותם", "והרי", "הן", "בשוויהן", "דברי", "רשב\"ג", "שרבן", "שמעון", "בן", "גמליאל", "אומר", "במקום", "שנהגו", "שלא", "לפורטן", "שמין", "אותם", "והרי", "הן", "בשוויהן"]
def paragraph8 : List String := ["מ\"מ", "ככליו", "מיבעי", "ליה", "קשיא", "איבעית", "אימא", "הכא", "במאי", "עסקינן", "בדהבא", "פריכא", "רב", "אשי", "אמר", "בממלא"]

def words : List String := paragraph7 ++ paragraph8
abbrev appraised (coins customNotToExchange : Bool) := !coins || customNotToExchange

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 34).take 5 = ["שרבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «rav-ashi» then decide ((words.drop 60).take 4 = ["רב", "אשי", "אמר", "בממלא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 4 = ["זהב", "הרי", "הוא", "ככלים"]) ∧
    (appraised false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["שמין", "אותם", "והרי", "הן", "בשוויהן"]) ∧
    (appraised true true = true ∧ appraised true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldPiecesAndGoldDinars
