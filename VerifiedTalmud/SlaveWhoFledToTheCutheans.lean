import VerifiedTalmud.Catalog
/-! 45a:10–11. The flag marks a slave who fled from abroad into the Land of Israel. The first flag marks an explanation that is the plain sense of the verses; the second whether they accept such readings. -/
namespace Talmud.SlaveWhoFledToTheCutheans
open Catalog

def paragraph10 : List String := ["רב", "חסדא", "ערק", "ליה", "עבדא", "לבי", "כותאי", "שלח", "להו", "הדרוה", "ניהלי", "שלחו", "ליה", "לא", "תסגיר", "עבד", "אל", "אדוניו", "(שלח", "להו", "(דברים", "כב,", "ג)", "וכן", "תעשה", "לחמורו", "וכן", "תעשה", "לשמלתו", "וכן", "תעשה", "לכל", "אבידת", "אחיך", "שלחו", "ליה", "והכתיב", "לא", "תסגיר", "עבד", "אל", "אדוניו)", "שלח", "להו", "ההוא", "בעבד", "שברח", "מחו\"ל", "לארץ", "וכדרבי", "אחי", "ברבי", "יאשיה"]
def paragraph11 : List String := ["ומאי", "שנא", "דשלח", "להו", "כדר'", "אחי", "בר'", "יאשיה", "משום", "דמשמע", "להו", "קראי"]

def words : List String := paragraph10 ++ paragraph11
abbrev mustReturn (fledIntoTheLand : Bool) := !fledIntoTheLand
abbrev persuades (plainSense acceptedByThem : Bool) := plainSense && acceptedByThem

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 44).take 3 = ["ההוא", "בעבד", "שברח"]) ∧
    (mustReturn f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 61).take 4 = ["משום", "דמשמע", "להו", "קראי"]) ∧
    (persuades true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SlaveWhoFledToTheCutheans
