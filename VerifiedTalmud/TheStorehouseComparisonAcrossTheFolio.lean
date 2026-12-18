import VerifiedTalmud.Catalog
import VerifiedTalmud.BuiltTheRibIntoEve
/-! 18b:1. The comparison completes the second interpretation about Eve at 18a:28, given by Rav Ḥisda or alternatively by a baraita. Preserve both attributions. Model only the relative widths in the text’s simile. Adding the same amount to both widths preserves their order, without any anatomical claim. -/
namespace Talmud.TheStorehouseComparisonAcrossTheFolio
open Catalog

def words : List String := ["אוצר", "מה", "אוצר", "זה", "רחב", "מלמטה", "וקצר", "מלמעלה", "כדי", "לקבל", "את", "הפירות", "אף", "האשה", "רחבה", "מלמטה", "וקצרה", "מלמעלה", "כדי", "לקבל", "את", "הולד"]

abbrev shape1644 (bottom top : Nat) := top < bottom
abbrev reading1644 := Talmud.BuiltTheRibIntoEve.explanationOf
def inPassage (p : Person) : Bool := [«rav-chisda»,«eve»].contains p

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «eve» = true ∧
     (words.drop 0).take 8 = ["אוצר", "מה", "אוצר", "זה", "רחב", "מלמטה", "וקצר", "מלמעלה"]) ∧
    (reading1644 «rav-chisda» = 2 ∧ Talmud.BuiltTheRibIntoEve.paragraph28.getLast? = some "כבניין") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b t k : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «eve» = true ∧
     (words.drop 12).take 6 = ["אף", "האשה", "רחבה", "מלמטה", "וקצרה", "מלמעלה"]) ∧
    (shape1644 (b+k) (t+k) ↔ shape1644 b t) := by
  refine ⟨by decide, ?_⟩
  unfold shape1644
  omega

end Talmud.TheStorehouseComparisonAcrossTheFolio
