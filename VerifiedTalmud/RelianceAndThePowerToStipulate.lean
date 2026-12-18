import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66a:6. Rav Aḥa of Difti asks Ravina about the authority to stipulate. Under the stated answer her undertaking alone cannot add a condition. Compare the rejected possibility with the reply. The difference requires both her undertaking and his reliance in the absence of an explicit condition from him. -/
namespace Talmud.RelianceAndThePowerToStipulate
open Catalog

def words : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ואי", "לאו", "פטומי", "מילי", "מאי", "בדידה", "קיימא", "למישדי", "תנאה", "בגיטא", "בדידיה", "קיימא", "למשדי", "תנאה", "מהו", "דתימא", "הוא", "גופיה", "אדעתא", "דידה", "קא", "גמיר", "ויהיב", "גיטא", "קא", "משמע", "לן:"]

abbrev conditional1350 (allowReliance explicitByHim herTerms relies : Bool) := explicitByHim || (allowReliance && herTerms && relies)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 1).take 3 = ["רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 4).take 1 = ["לרבינא"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 10 = ["מאי", "בדידה", "קיימא", "למישדי", "תנאה", "בגיטא", "בדידיה", "קיימא", "למשדי", "תנאה"]) ∧
    (conditional1350 false false h r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (e h r : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 19).take 13 = ["מהו", "דתימא", "הוא", "גופיה", "אדעתא", "דידה", "קא", "גמיר", "ויהיב", "גיטא", "קא", "משמע", "לן:"]) ∧
    (conditional1350 true e h r ≠ conditional1350 false e h r ↔ e = false ∧ h = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> cases r <;> decide

end Talmud.RelianceAndThePowerToStipulate
