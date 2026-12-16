import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 58b:1. Rabbi Ḥiyya bar Avin first understood Rav Huna’s expression as rejecting his interpretation. Rav Huna refers to Huzal and identifies Rav Asi of that town as agreeing with the listener. -/
namespace Talmud.TheWordHeardAsDismissal
open Catalog

def words : List String := ["א\"ל", "הוצאה", "את", "איכסיף", "הוא", "סבר", "משמעתא", "קאמר", "ליה", "א\"ל", "הכי", "קאמינא", "רב", "אסי", "דהוצל", "קאי", "כותיך"]

abbrev hearing280 (geographic : Bool) := if geographic then "agreement" else "dismissal"

def inPassage (p : Person) : Bool :=
  if p = «rav-asi-of-huzal» then decide ((words.drop 12).take 3 = ["רב", "אסי", "דהוצל"]) else
  false

theorem textualCase  :
    (inPassage «rav-asi-of-huzal» = true ∧
     (words.drop 1).take 8 = ["הוצאה", "את", "איכסיף", "הוא", "סבר", "משמעתא", "קאמר", "ליה"]) ∧
    (hearing280 false = "dismissal") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    (inPassage «rav-asi-of-huzal» = true ∧
     (words.drop 10).take 7 = ["הכי", "קאמינא", "רב", "אסי", "דהוצל", "קאי", "כותיך"]) ∧
    (hearing280 g = "agreement" ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheWordHeardAsDismissal
