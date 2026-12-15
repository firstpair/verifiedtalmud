import VerifiedTalmud.Catalog
/-! 52a:15. He sold land and bought oxen and Rabbi Yehoshua ben Levi said nothing; flags: an ox counts as a field, the trade is for the orphans. He held like Rabbi Yose (ben Ḥalafta, a baraita), who called his ox “my field”: it is the source of the field’s yield. -/
namespace Talmud.StewardSoldLandBoughtOxen
open Catalog

def words : List String := ["ההוא", "אפוטרופוס", "דהוה", "בשבבותיה", "דר'", "יהושע", "בן", "לוי", "דהוה", "קא", "מזבין", "ארעא", "וזבין", "תורי", "ולא", "אמר", "ליה", "ולא", "מידי", "סבר", "לה", "כר'", "יוסי", "דתניא", "א\"ר", "יוסי", "מימי", "לא", "קריתי", "לאשתי", "אשתי", "ולשורי", "שורי", "אלא", "לאשתי", "ביתי", "ולשורי", "שדי"]

abbrev mayExchange (oxIsField forOrphans : Bool) : Bool := oxIsField && forOrphans

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 1 = ["יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 11 = ["דהוה", "קא", "מזבין", "ארעא", "וזבין", "תורי", "ולא", "אמר", "ליה", "ולא", "מידי"]) ∧
    (mayExchange true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 2 = ["ולשורי", "שדי"]) ∧
    (mayExchange true true = true ∧ mayExchange false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StewardSoldLandBoughtOxen
