import VerifiedTalmud.Catalog
/-! 48a:6. The second flag marks a perforation at the place where the lung naturally adheres, following the resolution in this paragraph. Both cases assume the wall covers the hole. -/
namespace Talmud.LungSealedByWall
open Catalog

def words : List String := ["ומי", "אמר", "רב", "נחמן", "הכי", "והאמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "ריאה", "שנקבה", "ודופן", "סותמתה", "כשרה", "לא", "קשיא", "התם", "במקום", "רביתא", "הכא", "שלא", "במקום", "רביתא"]

abbrev kosher (sealed attachment : Bool) := sealed && attachment

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 7).take 3 = ["יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 5 = ["ריאה", "שנקבה", "ודופן", "סותמתה", "כשרה"]) ∧
    (kosher s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 7 = ["התם", "במקום", "רביתא", "הכא", "שלא", "במקום", "רביתא"]) ∧
    (kosher true a ≠ kosher true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LungSealedByWall
