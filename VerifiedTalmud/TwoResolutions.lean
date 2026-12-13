import VerifiedTalmud.Catalog
/-! 11a:11. Two explanations of differing rules for festival work. -/
namespace Talmud.TwoResolutions
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "חסדא", "יאמרו", "קלא", "רבה", "אסיר", "קלא", "זוטר", "שרי", "אלא", "אמר", "רב", "חסדא", "לא", "קשיא", "הא", "במגלי", "הא", "בחציני", "רב", "פפא", "אמר", "כאן", "קודם", "גזירה", "כאן", "לאחר", "גזירה"]

def basis (p : Person) (first : Bool) :=
  if p = «rav-chisda» then words[if first then 18 else 20]? else
  if p = «rav-pappa» then words[if first then 25 else 28]? else none
theorem pair : (basis «rav-chisda» true,basis «rav-chisda» false) = (some "במגלי",some "בחציני") ∧
    (basis «rav-pappa» true,basis «rav-pappa» false) = (some "קודם",some "לאחר") := by decide
theorem disjoint (i j : Bool) : basis «rav-chisda» i ≠ basis «rav-pappa» j := by cases i <;> cases j <;> decide

end Talmud.TwoResolutions
