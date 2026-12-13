import VerifiedTalmud.Catalog
/-! 87a:11. Model only taking the prescribed step for the grievance. Actual forgiveness is a separate question. Hold the verbal grievance fixed and suppose friends have been enlisted. The two branches still differ when payment is withheld. -/
namespace Talmud.IsaacAppeasementBranches
open Catalog

def words : List String := ["אמר", "ר'", "יצחק", "כל", "המקניט", "את", "חבירו", "אפילו", "בדברים", "צריך", "לפייסו", "שנאמר", "(משלי", "ו,", "א)", "בני", "אם", "ערבת", "לרעך", "תקעת", "לזר", "כפיך", "נוקשת", "באמרי", "פיך", "עשה", "זאת", "אפוא", "בני", "והנצל", "כי", "באת", "בכף", "רעך", "לך", "התרפס", "ורהב", "רעיך", "אם", "ממון", "יש", "בידך", "התר", "לו", "פסת", "יד", "ואם", "לאו", "הרבה", "עליו", "ריעים"]

abbrev address (money verbal paid friends : Bool) := (money = true ∨ verbal = true) ∧ (if money then paid = true else friends = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  false

theorem textualCase (money verbal paid : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 4 = ["אפילו", "בדברים", "צריך", "לפייסו"] ∧
     (words.drop 38).take 4 = ["אם", "ממון", "יש", "בידך"] ∧
     (words.drop 46).take 5 = ["ואם", "לאו", "הרבה", "עליו", "ריעים"]) ∧
    ((address money verbal paid true ∧ ¬ address money verbal paid false) ↔ money = false ∧ verbal = true) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases verbal <;> cases paid <;> decide

theorem consequence (money : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 38).take 8 = ["אם", "ממון", "יש", "בידך", "התר", "לו", "פסת", "יד"] ∧
     (words.drop 46).take 5 = ["ואם", "לאו", "הרבה", "עליו", "ריעים"]) ∧
    (address money true false true ↔ money = false) := by
  refine ⟨by decide, ?_⟩
  cases money <;> decide

end Talmud.IsaacAppeasementBranches
