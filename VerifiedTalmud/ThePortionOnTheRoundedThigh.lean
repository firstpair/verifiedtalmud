import VerifiedTalmud.Catalog
/-! 96a:11. Model Shmuel’s limitation of the Torah prohibition alone. The second flag marks the region described by the verse. Fix nerve identity and vary location. The quantity eaten and liability for punishment are separate issues. -/
namespace Talmud.ThePortionOnTheRoundedThigh
open Catalog

def words : List String := ["האוכל", "מגיד", "הנשה", "[וכו']:", "אמר", "שמואל", "לא", "אסרה", "תורה", "אלא", "שעל", "הכף", "בלבד", "שנאמר", "(בראשית", "לב,", "לג)", "על", "כף", "הירך"]

abbrev withinScope (nerve onSpoon : Bool) := nerve && onSpoon

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 7 = ["לא", "אסרה", "תורה", "אלא", "שעל", "הכף", "בלבד"]) ∧
    (withinScope n false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 3 = ["על", "כף", "הירך"]) ∧
    (withinScope true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePortionOnTheRoundedThigh
