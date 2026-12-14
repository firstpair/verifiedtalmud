import VerifiedTalmud.Catalog
/-! 139b:8–9. Count stopping the barrel spout with garlic and crossing on the ferry while asleep as one each. The scholar is Rav Huna bar Ḥiyyun, or by another version bar Ḥalvan. The flags mark that only a rabbinic prohibition is circumvented and that the actor is a Torah scholar, who will not come to do the act openly. -/
namespace Talmud.GarlicInTheSpout
open Catalog

def paragraph8 : List String := ["אמרו", "ליה", "רבנן", "לרב", "אשי", "חזי", "מר", "האי", "צורבא", "מרבנן", "ורב", "הונא", "ב\"ר", "חיון", "שמיה", "ואמרי", "לה", "רב", "הונא", "בר'", "חלוון", "שמיה", "דשקל", "ברא", "דתומא", "ומנח", "בברזא", "דדנא", "ואמר", "לאצנועיה", "קמיכוינא", "ואזיל", "ונאים", "במברא", "ועבר", "להך", "גיסא", "וסייר", "פירי", "ואמר", "אנא", "למינם", "קמיכוינא"]
def paragraph9 : List String := ["אמר", "להו", "הערמה", "קאמרת", "הערמה", "בדרבנן", "היא", "וצורבא", "מרבנן", "לא", "אתי", "למיעבד", "לכתחילה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev tolerated (rabbinicOnly scholar : Bool) := rabbinicOnly && scholar

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rav-huna-b-chiyun» then decide ((words.drop 13).take 2 = ["חיון", "שמיה"]) else
  false

theorem textualCase (spout ferry : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-chiyun» = true ∧
     (words.drop 22).take 6 = ["דשקל", "ברא", "דתומא", "ומנח", "בברזא", "דדנא"]) ∧
    (spout = 1 → ferry = 1 → spout + ferry = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-chiyun» = true ∧
     (words.drop 47).take 3 = ["הערמה", "בדרבנן", "היא"] ∧
     (words.drop 50).take 6 = ["וצורבא", "מרבנן", "לא", "אתי", "למיעבד", "לכתחילה:"]) ∧
    (tolerated r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.GarlicInTheSpout
