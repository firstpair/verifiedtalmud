import VerifiedTalmud.Catalog
/-! 89a:14. To him. The injurer. -/
namespace Talmud.SellToTheInjurer
open Catalog

def words : List String := ["וכי", "תימא", "זבינא", "ניהליה", "לההוא", "דחבלה", "ביה", "בטובת", "הנאה"]

abbrev sells4922 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכי", "תימא", "זבינא", "ניהליה"]) ∧
    (sells4922 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["לההוא", "דחבלה", "ביה", "בטובת", "הנאה"]) ∧
    (sells4922 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellToTheInjurer
