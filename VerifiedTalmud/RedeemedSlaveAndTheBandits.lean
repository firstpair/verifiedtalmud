import VerifiedTalmud.Catalog
/-! 37b:14–17. The flags mark redemption in the name of freedom and following Rabban Shimon ben Gamliel. Ḥizkiya gives the reason: otherwise every slave would hand himself to raiders to be freed. The plain name Ḥizkiya is taken as Ḥizkiya son of Rabbi Ḥiyya. Reason 1 is the comparison with redeeming free men (before the owner despaired); reason 2 is Ḥizkiya’s (after despair). Rava says Rabban Shimon ben Gamliel answered both possible readings of the Rabbis. -/
namespace Talmud.RedeemedSlaveAndTheBandits
open Catalog

def paragraph14 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "בין", "כך", "ובין", "כך", "ישתעבד", "כדחזקיה", "דאמר", "חזקיה", "מפני", "מה", "אמרו", "בין", "כך", "ובין", "כך", "ישתעבד", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ומפיל", "עצמו", "לגייסות", "ומפקיע", "עצמו", "מיד", "רבו"]
def paragraph15 : List String := ["מיתיבי", "אמר", "להן", "רשב\"ג", "כשם", "שמצוה", "לפדות", "את", "בני", "חורין", "כך", "מצוה", "לפדות", "את", "העבדים", "בשלמא", "לאביי", "דאמר", "לפני", "יאוש", "היינו", "דקאמר", "כשם"]
def paragraph16 : List String := ["אלא", "לרבא", "דאמר", "לאחר", "יאוש", "האי", "כשם", "משום", "דחזקיה", "הוא"]
def paragraph17 : List String := ["אמר", "לך", "רבא", "רשב\"ג", "לא", "הוי", "ידע", "מאי", "קאמרי", "רבנן", "והכי", "קאמר", "להו", "אי", "לפני", "יאוש", "קאמריתו", "היינו", "כשם", "אי", "לאחר", "יאוש", "קאמריתו", "כדחזקיה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev remainsSlave (redeemedAsFree followsRSG : Bool) := !redeemedAsFree || followsRSG
abbrev reasonForRSG (beforeDespair : Bool) : Nat := if beforeDespair then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 11).take 3 = ["דאמר", "חזקיה", "מפני"]) else
  if p = «rava» then decide ((words.drop 67).take 3 = ["אמר", "לך", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 9 = ["שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ומפיל", "עצמו", "לגייסות"]) ∧
    (remainsSlave true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 80).take 11 = ["אי", "לפני", "יאוש", "קאמריתו", "היינו", "כשם", "אי", "לאחר", "יאוש", "קאמריתו", "כדחזקיה"]) ∧
    (reasonForRSG true = 1 ∧ reasonForRSG false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemedSlaveAndTheBandits
