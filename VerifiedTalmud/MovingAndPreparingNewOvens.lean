import VerifiedTalmud.Catalog
/-! 34a:8. The first component tracks moving the new vessel in the courtyard. The second tracks the listed treatments, distinguishing immediate baking from hardening. Hardening the vessel for future use is excluded. The baraita allows treatment for baking on the festival itself. -/
namespace Talmud.MovingAndPreparingNewOvens
open Catalog

def words : List String := ["ת\"ר", "תנור", "וכירים", "חדשים", "הרי", "הן", "ככל", "הכלים", "הנטלין", "בחצר", "אבל", "אין", "סכין", "אותם", "שמן", "ואין", "טשין", "אותן", "במטלית", "ואין", "מפיגין", "אותן", "בצונן", "כדי", "לחסמן", "ואם", "בשביל", "לאפות", "הרי", "זה", "מותר:"]

abbrev oven120 (baking : Bool) := (true,baking)

theorem textualCase (b : Bool) :
    ((words.drop 1).take 9 = ["תנור", "וכירים", "חדשים", "הרי", "הן", "ככל", "הכלים", "הנטלין", "בחצר"]) ∧
    ((oven120 b).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 23).take 8 = ["כדי", "לחסמן", "ואם", "בשביל", "לאפות", "הרי", "זה", "מותר:"]) ∧
    ((oven120 b).1 ≠ (oven120 b).2 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MovingAndPreparingNewOvens
