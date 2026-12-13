import VerifiedTalmud.Catalog
/-! 41b:14. Separate repayment from the recollection of the bystanders. -/
namespace Talmud.WitnessMemory
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "הב", "לי", "מאה", "זוזי", "דמסיקנא", "בך", "א\"ל", "לא", "פרעתיך", "בפני", "פלוני", "ופלוני", "אתו", "פלוני", "ופלוני", "אמרי", "לא", "היו", "דברים", "מעולם", "סבר", "רב", "ששת", "למימר", "הוחזק", "כפרן", "אמר", "ליה", "רבא", "כל", "מילתא", "דלא", "רמיא", "עליה", "דאינש", "לאו", "אדעתיה"]

def discredited (p : Person) (denied required : Bool) :=
  denied && (decide (p = «rav-sheshet») || (decide (p = «rava») && required))
theorem stated : discredited «rav-sheshet» true false ≠ discredited «rava» true false ∧
    (words.drop 14).take 2 = (words.drop 17).take 2 ∧ (words.drop 6).take 2 = ["מאה","זוזי"] := by decide
theorem insufficient : ¬ ∀ paid witnessed : Bool, witnessed = false → paid = false := by
  intro h
  have := h true false rfl
  contradiction

end Talmud.WitnessMemory
