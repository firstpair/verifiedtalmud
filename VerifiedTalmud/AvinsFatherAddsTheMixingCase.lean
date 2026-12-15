import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:8. His version begins with rendering produce impure and pouring a libation. The attribution is to the father. Mixing teruma into ordinary produce is added, leaving both earlier cases in place. -/
namespace Talmud.AvinsFatherAddsTheMixingCase
open Catalog

def words : List String := ["ולהא", "דתני", "אבוה", "דר'", "אבין", "בראשונה", "היו", "אומרים", "המטמא", "והמנסך", "חזרו", "לומר", "אף", "המדמע", "כל", "הני", "למה", "לי"]

abbrev fines (later : Bool) := ["impurity","libation"] ++ (if later then ["mixing"] else [])

def inPassage (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((words.drop 2).take 3 = ["אבוה", "דר'", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 2).take 8 = ["אבוה", "דר'", "אבין", "בראשונה", "היו", "אומרים", "המטמא", "והמנסך"]) ∧
    (fines false = ["impurity","libation"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 10).take 4 = ["חזרו", "לומר", "אף", "המדמע"]) ∧
    ((fines true).take 2 = fines false ∧ (fines true).drop 2 = ["mixing"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvinsFatherAddsTheMixingCase
