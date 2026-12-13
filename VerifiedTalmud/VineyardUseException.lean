import VerifiedTalmud.Catalog
/-! 24b:10. The customary-use condition in Abaye’s explanation of diverse kinds in a vineyard. Other requirements for liability are held fixed. -/
namespace Talmud.VineyardUseException
open Catalog

def words : List String := ["אמר", "אביי", "הכל", "מודים", "בכלאי", "הכרם", "שלוקין", "עליהן", "אפילו", "שלא", "כדרך", "הנאתן", "מאי", "טעמא", "משום", "דלא", "כתיב", "בהו", "אכילה"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false
def passesUseTest (eatingWritten usual : Bool) := !eatingWritten || usual

theorem exception (u : Bool) :
    named «abaye» = true ∧
    (words.drop 8).take 4 = ["אפילו", "שלא", "כדרך", "הנאתן"] ∧
    (words.drop 14).take 5 = ["משום", "דלא", "כתיב", "בהו", "אכילה"] ∧
    (passesUseTest false u = true) := by
  cases u <;> decide

theorem distinctive (u : Bool) :
    named «abaye» = true ∧
    (words.drop 2).take 4 = ["הכל", "מודים", "בכלאי", "הכרם"] ∧
    (words.drop 8).take 4 = ["אפילו", "שלא", "כדרך", "הנאתן"] ∧
    (passesUseTest false u ≠ passesUseTest true u ↔ u = false) := by
  cases u <;> decide

end Talmud.VineyardUseException
