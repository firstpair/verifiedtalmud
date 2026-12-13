import VerifiedTalmud.Catalog
/-! 50a:2. The effect of designating fleece for insulation. -/
namespace Talmud.WoolDesignation
open Catalog

def words : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "אמר", "רבא", "לא", "שנו", "אלא", "שלא", "יחדן", "להטמנה", "אבל", "יחדן", "להטמנה", "מטלטלין", "אותן"]

def mobile (p : Person) (setAside : Bool) := decide (p = «rava») && setAside
theorem wording : (words.drop 11).take 2 = (words.drop 14).take 2 ∧ words[10]? = some "שלא" ∧
    mobile «rava» false = false ∧ mobile «rava» true = true := by decide
theorem determine (a b : Bool) : mobile «rava» a = mobile «rava» b ↔ a = b := by cases a <;> cases b <;> decide

end Talmud.WoolDesignation
