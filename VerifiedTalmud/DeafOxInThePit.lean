import VerifiedTalmud.Catalog
/-! 54a:13–14. The first flag marks an ox that is itself impaired, the second an impaired owner. If the mishna spoke of the owner, a competent owner’s ox would be exempt, which cannot be. The ox itself is deaf, foolish or young, and the owner of the pit is liable for it. -/
namespace Talmud.DeafOxInThePit
open Catalog

def paragraph13 : List String := ["נפל", "לתוכו", "שור", "חרש", "שוטה", "וקטן", "חייב:", "מאי", "שור", "חרש", "שוטה", "וקטן", "אילימא", "שור", "של", "חרש", "שור", "של", "שוטה", "שור", "של", "קטן", "הא", "שור", "של", "פקח", "פטור"]
def paragraph14 : List String := ["אמר", "רבי", "יוחנן", "שור", "שהוא", "חרש", "שור", "שהוא", "שוטה", "שור", "שהוא", "קטן"]

def words : List String := paragraph13 ++ paragraph14
abbrev pitOwnerLiable (oxImpaired ownerImpaired : Bool) : Bool := oxImpaired || !ownerImpaired

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 5 = ["הא", "שור", "של", "פקח", "פטור"]) ∧
    (pitOwnerLiable o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 6 = ["שור", "שהוא", "חרש", "שור", "שהוא", "שוטה"]) ∧
    (pitOwnerLiable true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DeafOxInThePit
