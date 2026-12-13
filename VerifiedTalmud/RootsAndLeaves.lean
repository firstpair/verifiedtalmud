import VerifiedTalmud.Catalog
/-! 53a:12. Two parts of the same named plant. -/
namespace Talmud.RootsAndLeaves
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "הכי", "קאמר", "אין", "לי", "אלא", "עיקר", "מעלה", "עשן", "עלה", "מעלה", "עשן", "מניין", "ת\"ל", "וכסה"]

def clause (p : Person) (leaf : Bool) := if p = «abaye» then (words.drop (if leaf then 11 else 8)).take 3 else []
theorem samePlant : (clause «abaye» true).tail = (clause «abaye» false).tail ∧
    (clause «abaye» true).tail = ["מעלה","עשן"] ∧ words[16]? = some "וכסה" := by decide
theorem difference (a b : Bool) : (clause «abaye» a).head? = (clause «abaye» b).head? ↔ a = b := by
  cases a <;> cases b <;> decide

end Talmud.RootsAndLeaves
