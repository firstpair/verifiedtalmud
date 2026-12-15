import VerifiedTalmud.Catalog
/-! 30a:10–12. Not three (הוו תלתא is the rejected reading) but two: payment to a harlot and the price of a dog. Had both meant payment the verse would say “payment of a harlot or a dog”; writing “price” makes two separate categories. -/
namespace Talmud.PriceOfADogIsAnExchange
open Catalog

def paragraph10 : List String := ["אימא", "אתנן", "זונה", "(א\"כ", "לא", "קרב", "הוו", "תלתא", "(דברים", "כג,", "יט)", "גם", "שניהם", "ולא", "שלשה)"]
def paragraph11 : List String := ["מי", "קאמרינן", "אנן", "אתנן", "ומחיר", "אתנן", "ולא", "מחיר", "קאמרינן"]
def paragraph12 : List String := ["א\"כ", "נימא", "קרא", "לא", "תביא", "אתנן", "זונה", "וכלב", "מדכתיב", "אתנן", "זונה", "ומחיר", "כלב", "ש\"מ"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev categories (harlotPay dogPrice : Bool) : Nat := (if harlotPay then 1 else 0) + (if dogPrice then 1 else 0)

theorem textualCase  :
    ((words.drop 6).take 2 = ["הוו", "תלתא"]) ∧
    (categories true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 6 = ["מדכתיב", "אתנן", "זונה", "ומחיר", "כלב", "ש\"מ"]) ∧
    (categories true true ≠ categories true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriceOfADogIsAnExchange
