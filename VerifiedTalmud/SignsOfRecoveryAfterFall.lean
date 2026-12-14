import VerifiedTalmud.Catalog
/-! 51b:9. The flags record stretching a foreleg to stand and lifting a leg to walk, even without standing or walking. Rav Yirmeya bar Aḥa, who reports this, has no catalog entry. Rav Ḥisda names a different sign, stirring to stand, which is not compared here. -/
namespace Talmud.SignsOfRecoveryAfterFall
open Catalog

def words : List String := ["אמר", "רב", "ירמיה", "בר", "אחא", "אמר", "רב", "פשטה", "ידה", "לעמוד", "אע\"פ", "שלא", "עמדה", "עקרה", "רגלה", "להלך", "אע\"פ", "שלא", "הלכה", "ורב", "חסדא", "אמר", "ניערה", "לעמוד", "אע\"פ", "שלא", "עמדה"]

abbrev ravSign (stretched lifted : Bool) := stretched || lifted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "פשטה"]) else
  if p = «rav-chisda» then decide ((words.drop 20).take 1 = ["חסדא"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 7).take 3 = ["פשטה", "ידה", "לעמוד"] ∧
     (words.drop 13).take 3 = ["עקרה", "רגלה", "להלך"]) ∧
    (ravSign s l = false ↔ s = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 5 = ["ורב", "חסדא", "אמר", "ניערה", "לעמוד"]) ∧
    (ravSign s l = true ↔ s = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.SignsOfRecoveryAfterFall
