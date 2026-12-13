import VerifiedTalmud.Catalog
/-! 54a:3. The proposed stipulation for one corner alone, with Judah and Benjamin as the two territories considered. -/
namespace Talmud.AltarVerticalDivision
open Catalog

def words : List String := ["ואי", "אמרת", "לא", "היה", "לה", "יסוד", "באוירא", "בעלמא", "הוא", "דקא", "עביד", "אמר", "רב", "נחמן", "בר", "יצחק", "אימר", "כך", "התנו", "אוירא", "דבנימין", "קרקע", "דיהודה"]

def named (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 11).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false
def splitPortion (airBenjamin soilBenjamin : Bool) := airBenjamin && !soilBenjamin

theorem boundary (a s : Bool) :
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 16).take 3 = ["אימר", "כך", "התנו"] ∧
    (words.drop 19).take 4 = ["אוירא", "דבנימין", "קרקע", "דיהודה"] ∧
    (splitPortion a s = true ↔ a = true ∧ s = false) := by
  cases a <;> cases s <;> decide

theorem notUniform (b : Bool) :
    named «rav-nahman-b-yitzhak» = true ∧
    (words.drop 2).take 4 = ["לא", "היה", "לה", "יסוד"] ∧
    (words.drop 6).take 2 = ["באוירא", "בעלמא"] ∧
    (splitPortion b b = false) := by
  cases b <;> decide

end Talmud.AltarVerticalDivision
