import VerifiedTalmud.Catalog
/-! 85b:9–10. Rav Ashi proposes a case of doubt. After the question invoking Rabbi Mattia ben Ḥeresh, Mar bar Rav Ashi proposes certainty. The two proposed examples have distinct proponents. Within the two proposals, the distinction between certainty and doubt determines the proponent uniquely. This records the course of the exchange without accepting the earlier case as conclusive. -/
namespace Talmud.AshiAndHisSonOnTheTwoCases
open Catalog

def paragraph9 : List String := ["ולר'", "אליעזר", "בן", "יעקב", "דאמר", "יש", "חלל", "מחייבי", "עשה", "הא", "לא", "מרגלא", "ליה", "ולא", "מידי", "אלא", "אמר", "רב", "אשי", "מחזיר", "ספק", "סוטתו", "איכא", "בינייהו"]
def paragraph10 : List String := ["מ\"ד", "דאורייתא", "הא", "נמי", "דאורייתא", "ומ\"ד", "מפני", "שהוא", "מרגילה", "הא", "היא", "מרגלא", "ליה", "ולר'", "מתיא", "בן", "חרש", "דאמר", "אפי'", "הלך", "בעלה", "להשקותה", "ובא", "עליה", "בדרך", "עשאה", "זונה", "הא", "לא", "מרגלא", "ליה", "ולא", "מידי", "אלא", "אמר", "מר", "בר", "רב", "אשי", "סוטה", "ודאי", "איכא", "בינייהו:"]

def words : List String := paragraph9 ++ paragraph10
def suggests (p : Person) (certain : Bool) := if certain then p = «mar-b-rav-ashi» else p = «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 17).take 2 = ["רב", "אשי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 59).take 4 = ["מר", "בר", "רב", "אשי"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 38).take 3 = ["מתיא", "בן", "חרש"]) else
  false

theorem textualCase (p q : Person) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 16).take 8 = ["אמר", "רב", "אשי", "מחזיר", "ספק", "סוטתו", "איכא", "בינייהו"] ∧
     (words.drop 57).take 10 = ["אלא", "אמר", "מר", "בר", "רב", "אשי", "סוטה", "ודאי", "איכא", "בינייהו:"]) ∧
    (suggests p false → suggests q true → p ≠ q) := by
  refine ⟨by decide, ?_⟩
  simp [suggests]; rintro rfl rfl; decide

theorem consequence (p q : Person) (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 38).take 3 = ["מתיא", "בן", "חרש"] ∧
     (words.drop 63).take 4 = ["סוטה", "ודאי", "איכא", "בינייהו:"]) ∧
    (suggests p a → suggests q b → (p = q ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [suggests] <;> rintro rfl rfl <;> decide

end Talmud.AshiAndHisSonOnTheTwoCases
