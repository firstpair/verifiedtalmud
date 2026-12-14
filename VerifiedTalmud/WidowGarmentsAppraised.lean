import VerifiedTalmud.Catalog
/-! 54a:21–22. Let the marriage contract equal the value of what she wears plus the remainder. Ravina rules like Rav. Ravina has namesakes and is not linked. The flag marks a fall in the price of the dowry goods. Rav Idi bar Avin gives the gain to the heirs. He has a namesake and is not linked. -/
namespace Talmud.WidowGarmentsAppraised
open Catalog

def paragraph21 : List String := ["כלתא", "דבי", "בר", "אלישיב", "הוה", "קא", "תבעה", "כתובתה", "מיתמי", "הוה", "קא", "ממטי", "להו", "לבי", "דינא", "אמרי", "זילא", "לן", "מילתא", "דתיזלי", "הכי", "אזלא", "לבישתינהו", "ואיכסתינהו", "לכוליה", "מנא", "אתו", "לקמיה", "דרבינא", "אמר", "להו", "הלכתא", "כוותיה", "דרב", "דאמר", "אלמנה", "שמין", "מה", "שעליה"]
def paragraph22 : List String := ["ההוא", "דאמר", "להו", "נדוניא", "לברת", "זל", "נדוניא", "א\"ר", "אידי", "בר", "אבין", "פורנא", "ליתמי"]

def words : List String := paragraph21 ++ paragraph22
abbrev toHeirs (priceFell : Bool) := priceFell

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 32).take 2 = ["כוותיה", "דרב"]) else
  false

theorem textualCase (k g r : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 35).take 4 = ["אלמנה", "שמין", "מה", "שעליה"]) ∧
    (k = g + r → k - g = r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 50).take 2 = ["פורנא", "ליתמי"]) ∧
    (toHeirs p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WidowGarmentsAppraised
