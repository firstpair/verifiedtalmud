import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:2. Count equal thirds in positive integer units. Combine the two outer segments. The analogy allows discontinuous reckoning here. Each uninterrupted proper run separately falls short of a majority. -/
namespace Talmud.TheInterruptedThirdsAtSura
open Catalog

def words : List String := ["איקלע", "רב", "נחמן", "לסורא", "בעו", "מיניה", "שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש", "מהו", "אמר", "להו", "לאו", "היינו", "דר'", "אלעזר", "בר", "מניומי", "דא\"ר", "אלעזר", "בר", "מניומי", "שחיטה", "העשויה", "כמסרק", "כשרה"]

abbrev proper (unitSize : Nat) := unitSize + unitSize

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-elazar-bar-minyumi» then decide ((words.drop 18).take 3 = ["אלעזר", "בר", "מניומי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-bar-minyumi» = true ∧
     (words.drop 6).take 6 = ["שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש"]) ∧
    (0 < n → 3*n < 2 * proper n) := by
  refine ⟨by decide, ?_⟩
  unfold proper; omega

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-bar-minyumi» = true ∧
     (words.drop 25).take 4 = ["שחיטה", "העשויה", "כמסרק", "כשרה"]) ∧
    (0 < n → 2*n < 3*n ∧ 3*n < 2 * proper n) := by
  refine ⟨by decide, ?_⟩
  unfold proper; omega

end Talmud.TheInterruptedThirdsAtSura
