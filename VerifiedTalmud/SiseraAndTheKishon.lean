import VerifiedTalmud.Catalog
/-! 118b:6–7. The flags mark the stars coming down on them and their iron spears growing hot. Once the stars descended, the spears heated and they went down to the Kishon to cool themselves. The Holy One told the Kishon to pay its guarantee: it swept them away and cast them into the sea. The guarantee is paid only if they are both swept and brought to the sea. -/
namespace Talmud.SiseraAndTheKishon
open Catalog

def paragraph6 : List String := ["כי", "אתא", "סיסרא", "[אתא", "עלייהו", "בדקרי", "דפרזלא", "הוציא", "הקב\"ה", "עליהם", "כוכבים", "ממסילותם", "דכתיב]", "(שופטים", "ה,", "כ)", "מן", "שמים", "נלחמו", "הכוכבים", "כיון", "דנחיתו", "כוכבי", "שמים", "עלייהו", "אקדירו", "הני", "דקרי", "דפרזלא", "נחיתו", "לאקרורי", "למיסחי", "נפשייהו", "בנחל", "קישון"]
def paragraph7 : List String := ["אמר", "לו", "הקב\"ה", "לנחל", "קישון", "לך", "והשלם", "ערבונך", "מיד", "גרפם", "נחל", "קישון", "והשליכן", "לים", "שנאמר", "(שופטים", "ה,", "כא)", "נחל", "קישון", "גרפם", "נחל", "קדומים", "מאי", "נחל", "קדומים", "נחל", "שנעשה", "ערב", "מקדם", "באותה", "שעה", "פתחו", "דגים", "של", "ים", "ואמרו", "ואמת", "ה'", "לעולם"]

def words : List String := paragraph6 ++ paragraph7
abbrev wentToKishon (starsDescended spearsHeated : Bool) : Bool := starsDescended && spearsHeated
abbrev guaranteePaid (swept toSea : Bool) : Bool := swept && toSea

def inPassage (p : Person) : Bool :=
  if p = «sisera» then decide ((words.drop 2).take 1 = ["סיסרא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «sisera» = true ∧
     (words.drop 25).take 4 = ["אקדירו", "הני", "דקרי", "דפרזלא"]) ∧
    (wentToKishon true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «sisera» = true ∧
     (words.drop 40).take 3 = ["לך", "והשלם", "ערבונך"]) ∧
    (guaranteePaid true s = s ∧ guaranteePaid false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SiseraAndTheKishon
