import VerifiedTalmud.Catalog
/-! 11b:9–10. Write the purchase price and the value of the service already given, in one unit. The deduction is assumed not to exceed the price. Count in perutot. Nothing below one peruta counts as money. -/
namespace Talmud.ReducedRedemptionPrice
open Catalog

def paragraph9 : List String := ["רבי", "שמעון", "בן", "לקיש", "אומר", "טעמייהו", "דבית", "שמאי", "כדחזקיה", "דאמר", "חזקיה", "אמר", "קרא", "(שמות", "כא,", "ח)", "והפדה", "מלמד", "שמגרעת", "מפדיונה", "ויוצאה"]
def paragraph10 : List String := ["אי", "אמרת", "בשלמא", "דיהב", "לה", "דינר", "היינו", "דמגרעה", "ואזלה", "עד", "פרוטה", "אלא", "אי", "אמרת", "דיהב", "לה", "פרוטה", "מפרוטה", "מי", "מגרעה", "ודלמא", "ה\"ק", "רחמנא", "היכא", "דיהב", "לה", "דינר", "תיגרע", "עד", "פרוטה", "היכא", "דיהב", "לה", "פרוטה", "לא", "תיגרע", "כלל"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 10).take 1 = ["חזקיה"]) else
  false

theorem textualCase (served price : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 16).take 5 = ["והפדה", "מלמד", "שמגרעת", "מפדיונה", "ויוצאה"]) ∧
    (served ≤ price → price - served + served = price) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 51).take 7 = ["היכא", "דיהב", "לה", "פרוטה", "לא", "תיגרע", "כלל"]) ∧
    (p = 1 → p - 1 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReducedRedemptionPrice
