import VerifiedTalmud.Catalog
/-! 86a:1. The flag says whether attached. Come down. -/
namespace Talmud.AttachedGoUp
open Catalog

def words : List String := ["יכול", "יחלוץ", "גידין", "ועצמות", "ויעלה", "בשר", "לגבי", "מזבח", "ת\"ל", "והקטיר", "הכהן", "את", "הכל", "הא", "כיצד", "מחוברין", "יעלו", "פירשו", "אפי'", "הן", "בראש", "המזבח", "ירדו"]

abbrev upAttached4353 (attached : Bool) : Bool := attached

theorem textualCase  :
    ((words.drop 15).take 2 = ["מחוברין", "יעלו"]) ∧
    (upAttached4353 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["פירשו", "אפי'", "הן", "בראש", "המזבח", "ירדו"]) ∧
    (upAttached4353 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttachedGoUp
