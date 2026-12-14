import VerifiedTalmud.Catalog
/-! 110a:6. The flag records improper conduct by the man. In this model they differ exactly in the man’s conduct. Rav Pappa gives a different account of the case. -/
namespace Talmud.ImproperActAnnulled
open Catalog

def words : List String := ["אמר", "רב", "פפא", "בנרש", "מינסב", "נסיבי", "והדר", "מותבי", "אבי", "כורסייא", "רב", "אשי", "אמר", "הוא", "עשה", "שלא", "כהוגן", "לפיכך", "עשו", "בו", "שלא", "כהוגן", "ואפקעינהו", "רבנן", "לקידושי", "מיניה"]

abbrev annulled (improper : Bool) := improper

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 10).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 13).take 9 = ["הוא", "עשה", "שלא", "כהוגן", "לפיכך", "עשו", "בו", "שלא", "כהוגן"]) ∧
    (annulled i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 4 = ["ואפקעינהו", "רבנן", "לקידושי", "מיניה"]) ∧
    (annulled a ≠ annulled b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ImproperActAnnulled
