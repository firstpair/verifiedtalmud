import VerifiedTalmud.Catalog
/-! 74a:11–12. There are three steps (warming, bringing, pressing), but where the buyer presses only two remain. Same model: three steps, but where the buyer fires them in the kiln, two remain for the seller; without that, three. -/
namespace Talmud.PriceForTheOliveVat
open Catalog

def paragraph11 : List String := ["ועל", "המעטן", "של", "זיתים:", "והא", "מחוסר", "מכמר", "ועיולי", "לבי", "דפי", "למידש", "ולמנגד", "תני", "רבי", "חייא", "על", "כומר", "של", "זיתים", "הא", "איכא", "תלת", "באתרא", "דההוא", "דזבין", "ההוא", "מנגיד:"]
def paragraph12 : List String := ["ועל", "הביצים", "של", "יוצר:", "אמאי", "והא", "מחוסר", "לפופי", "ויבושי", "עיולי", "לאתונא", "למשרף", "ולמיפק", "כגון", "דמלפפה", "ויבישו", "והא", "איכא", "תלת", "באתרא", "דההוא", "דזבין", "הוא", "דמפיק:"]

def words : List String := paragraph11 ++ paragraph12
abbrev remaining (steps buyerDoes : Nat) : Nat := steps - buyerDoes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 14).take 1 = ["חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 7 = ["תני", "רבי", "חייא", "על", "כומר", "של", "זיתים"]) ∧
    (remaining 3 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 43).take 7 = ["והא", "איכא", "תלת", "באתרא", "דההוא", "דזבין", "הוא"]) ∧
    (remaining 3 1 ≤ 2 ∧ remaining 3 0 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriceForTheOliveVat
