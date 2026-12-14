import VerifiedTalmud.Catalog
/-! 27a:13–14. The second flag marks the enactment proposed by Rabbi Yoḥanan ben Nuri. Rav Naḥman bar Yitzḥak adds that the enactment was made after his time. -/
namespace Talmud.RivalsPerformHalitza
open Catalog

def paragraph13 : List String := ["א\"ר", "אבא", "בר", "ממל", "הא", "מני", "ב\"ש", "היא", "דתנן", "בית", "שמאי", "מתירין", "הצרות", "לאחין", "אי", "הכי", "יבומי", "נמי", "תתייבם"]
def paragraph14 : List String := ["כרבי", "יוחנן", "בן", "נורי", "דאמר", "בואו", "ונתקן", "להם", "לצרות", "שיהו", "חולצות", "ולא", "מתייבמות", "והאמר", "מר", "לא", "הספיקו", "לגמור", "את", "הדבר", "עד", "שנטרפה", "השעה", "אמר", "רב", "נחמן", "בר", "יצחק", "אחריו", "חזרו", "ותקנו:"]

def words : List String := paragraph13 ++ paragraph14
abbrev leviratePermitted (shammaiView decree : Bool) := shammaiView && !decree
abbrev halitzaRequired (rival decree : Bool) := rival && decree

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 1).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 20).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 43).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 5 = ["בית", "שמאי", "מתירין", "הצרות", "לאחין"]) ∧
    (leviratePermitted true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 4 = ["שיהו", "חולצות", "ולא", "מתייבמות"]) ∧
    (halitzaRequired r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RivalsPerformHalitza
