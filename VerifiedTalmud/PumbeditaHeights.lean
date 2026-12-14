import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:1. Heights are in equal units; “to his middle” is taken as exactly half. “To his loins” is also taken as half, an assumption of the model. -/
namespace Talmud.PumbeditaHeights
open Catalog

def words : List String := ["פרשתבינא", "דפומבדיתא", "קאי", "ליה", "לאדא", "דיילא", "עד", "פלגיה", "וכולי", "עלמא", "קאי", "לפרשתבינא", "דפומבדיתא", "עד", "חרציה"]

def inPassage (p : Person) : Bool :=
  if p = «adda-the-attendant» then decide ((words.drop 4).take 2 = ["לאדא", "דיילא"]) else
  false

theorem textualCase (p adda : Nat) :
    (inPassage «adda-the-attendant» = true ∧
     (words.drop 2).take 6 = ["קאי", "ליה", "לאדא", "דיילא", "עד", "פלגיה"]) ∧
    (p > 0 → adda = 2 * p → p < adda) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e p adda : Nat) :
    (inPassage «adda-the-attendant» = true ∧
     (words.drop 8).take 7 = ["וכולי", "עלמא", "קאי", "לפרשתבינא", "דפומבדיתא", "עד", "חרציה"]) ∧
    (p = 2 * e → adda = 2 * p → adda = 4 * e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PumbeditaHeights
