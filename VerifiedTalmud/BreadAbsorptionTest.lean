import VerifiedTalmud.Catalog
/-! 112a:7. The three qualifications concern the bread case reported by Rav Nahman in Shmuel’s name. -/
namespace Talmud.BreadAbsorptionTest
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "ככר", "שחתך", "עליה", "בשר", "אסור", "לאכלה", "והני", "מילי", "דאסמיק", "והני", "מילי", "דאבריה", "והני", "מילי", "דאסמכיה", "אבל", "קלישתא", "לית", "לן", "בה"]

def named (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false
def barred (ruddy through thick : Bool) := ruddy && through && thick

theorem thickness (r t : Bool) :
    named «rav-nachman-b-yaakov» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 11).take 3 = ["והני", "מילי", "דאסמיק"] ∧
    (words.drop 14).take 3 = ["והני", "מילי", "דאבריה"] ∧
    (barred r t true ≠ barred r t false ↔ r = true ∧ t = true) := by
  cases r <;> cases t <;> decide

theorem thin (r t : Bool) :
    named «rav-nachman-b-yaakov» = true ∧
    named «shmuel-(amora)» = true ∧
    (words.drop 17).take 3 = ["והני", "מילי", "דאסמכיה"] ∧
    (words.drop 20).take 5 = ["אבל", "קלישתא", "לית", "לן", "בה"] ∧
    (barred r t false = false) := by
  cases r <;> cases t <;> decide

end Talmud.BreadAbsorptionTest
