import VerifiedTalmud.Catalog
/-! 26a:27–28. The flag records whether the person would desist because of the oath. This is the test Rav Ashi proposes for Rava’s question. The two branches are desisting because of the oath and desisting because of the object. -/
namespace Talmud.OathOrObjectLapse
open Catalog

def paragraph27 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "העלם", "זה", "וזה", "בידו", "מהו", "אמר", "ליה", "הרי", "העלם", "שבועה", "בידו", "וחייב", "אדרבה", "הרי", "העלם", "חפץ", "בידו", "ופטור"]
def paragraph28 : List String := ["אמר", "רב", "אשי", "חזינן", "אי", "מחמת", "שבועה", "קא", "פריש", "הרי", "העלם", "שבועה", "בידו", "וחייב", "אי", "מחמת", "חפץ", "קא", "פריש", "הרי", "העלם", "חפץ", "בידו", "ופטור"]

def words : List String := paragraph27 ++ paragraph28
abbrev liable (dueToOath : Bool) := dueToOath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["נחמן"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 1 = ["אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 5 = ["העלם", "זה", "וזה", "בידו", "מהו"] ∧
     (words.drop 12).take 5 = ["הרי", "העלם", "שבועה", "בידו", "וחייב"]) ∧
    (liable d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["אי", "מחמת", "שבועה", "קא", "פריש"] ∧
     (words.drop 37).take 5 = ["אי", "מחמת", "חפץ", "קא", "פריש"]) ∧
    (liable true ≠ liable false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathOrObjectLapse
