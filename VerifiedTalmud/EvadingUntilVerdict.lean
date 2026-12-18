import VerifiedTalmud.Catalog
/-! 17a:6. The flag says whether it was before the verdict. He could wait for the court. -/
namespace Talmud.EvadingUntilVerdict
open Catalog

def words : List String := ["מ\"ט", "אשתמוטי", "הוא", "קא", "משתמיט", "מיניה", "סבר", "עד", "דמעיינו", "בי", "רבנן", "בדיני"]

abbrev liar2990 (beforeVerdict : Bool) : Bool := !beforeVerdict

theorem textualCase  :
    ((words.drop 0).take 6 = ["מ\"ט", "אשתמוטי", "הוא", "קא", "משתמיט", "מיניה"]) ∧
    (liar2990 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["סבר", "עד", "דמעיינו", "בי", "רבנן", "בדיני"]) ∧
    (liar2990 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvadingUntilVerdict
