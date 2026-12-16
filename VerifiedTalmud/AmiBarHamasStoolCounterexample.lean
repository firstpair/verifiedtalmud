import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:1. Assume the permissive reading raised in the question. Distinguish indirect heating (zero), a facing flame (one), and use of the material itself (two). The stool consists of the wood itself. Its contrast with bread survives either position of the flame. -/
namespace Talmud.AmiBarHamasStoolCounterexample
open Catalog

def words : List String := ["מכלל", "דרבנן", "דפליגי", "עליה", "שרו", "אפי'", "כשאבוקה", "כנגדו", "אלא", "עצים", "דאיסורא", "לרבנן", "היכי", "משכחת", "להו", "א\"ר", "אמי", "בר", "חמא", "בשרשיפא"]

abbrev benefit104 (woodItself flameOpposite : Bool) : Nat := if woodItself then 2 else if flameOpposite then 1 else 0
abbrev directUse104 (w f : Bool) := decide (benefit104 w f = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ami-bar-hama» then decide ((words.drop 16).take 3 = ["אמי", "בר", "חמא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ami-bar-hama» = true ∧
     (words.drop 4).take 4 = ["שרו", "אפי'", "כשאבוקה", "כנגדו"] ∧
     (words.drop 9).take 6 = ["עצים", "דאיסורא", "לרבנן", "היכי", "משכחת", "להו"]) ∧
    (directUse104 false f = false ∧ (benefit104 false f = 1 ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-ami-bar-hama» = true ∧
     (words.drop 9).take 3 = ["עצים", "דאיסורא", "לרבנן"] ∧
     (words.drop 16).take 4 = ["אמי", "בר", "חמא", "בשרשיפא"]) ∧
    (directUse104 true f = true ∧ directUse104 true f ≠ directUse104 false f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AmiBarHamasStoolCounterexample
