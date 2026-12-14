import VerifiedTalmud.Catalog
/-! 69b:13. Assume four dinars to the sela and twelve monthly payments. The text gives only the thirty dinars and the monthly sela. A true flag means the cow was converted into a fixed monetary debt. -/
namespace Talmud.CowRentedMonthly
open Catalog

def words : List String := ["אמר", "רב", "ששת", "מ\"ט", "שתיק", "רב", "לא", "שמיעא", "ליה", "הא", "דתניא", "אע\"פ.", "שאמרו", "אין", "מקבלין", "צאן", "ברזל", "מישראל", "אבל", "מקבלין", "צאן", "ברזל", "מן", "הנכרים", "אבל", "אמרו", "השם", "פרה", "לחבירו", "ואמר", "לו", "הרי", "פרתך", "עשויה", "עלי", "בשלשים", "דינר", "ואני", "אעלה", "לך", "סלע", "בחדש", "מותר", "לפי", "שלא", "עשאה", "דמים"]

abbrev interest (fixedValue : Bool) := fixedValue

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  false

theorem textualCase (m y : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 31).take 11 = ["הרי", "פרתך", "עשויה", "עלי", "בשלשים", "דינר", "ואני", "אעלה", "לך", "סלע", "בחדש"]) ∧
    (m = 12 → y = 4*m → y = 48 ∧ 30 < y) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 42).take 5 = ["מותר", "לפי", "שלא", "עשאה", "דמים"]) ∧
    (interest f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CowRentedMonthly
