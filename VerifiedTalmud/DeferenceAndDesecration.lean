import VerifiedTalmud.Catalog
/-! 82a:14. Shmuel’s explanation sets aside deference to a teacher in a case of desecration of the Name. The exception changes the outcome only where deference was otherwise due. Withholding deference identifies this exception only if a duty of deference is already established. Its absence alone cannot establish desecration. -/
namespace Talmud.DeferenceAndDesecration
open Catalog

def words : List String := ["ושמואל", "אמר", "ראה", "שאין", "(משלי", "כא,", "ל)", "חכמה", "ואין", "תבונה", "ואין", "עצה", "נגד", "ה'", "כל", "מקום", "שיש", "חילול", "השם", "אין", "חולקין", "כבוד", "לרב", "ר'", "יצחק", "אמר", "ר\"א", "ראה", "שבא", "מלאך", "והשחית", "בעם"]

def deference (otherwiseDue desecration : Bool) := otherwiseDue && !desecration

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase (o d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 9 = ["כל", "מקום", "שיש", "חילול", "השם", "אין", "חולקין", "כבוד", "לרב"]) ∧
    (deference o d ≠ o ↔ o = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 6 = ["חכמה", "ואין", "תבונה", "ואין", "עצה", "נגד"] ∧
     (words.drop 19).take 4 = ["אין", "חולקין", "כבוד", "לרב"]) ∧
    ((deference true d = false ↔ d = true) ∧ deference false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeferenceAndDesecration
