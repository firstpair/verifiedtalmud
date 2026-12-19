import VerifiedTalmud.Catalog
/-! 2b:1–2. The flag says whether clear. A curse. -/
namespace Talmud.LikeDayOrLikeNight
open Catalog

def paragraph1 : List String := ["הא", "מדקאמר", "ובלילה", "יהי", "כגנב", "אלמא", "אור", "יממא", "הוא", "התם", "הכי", "קאמר", "אי", "פשיטא", "לך", "מילתא", "כנהורא", "דאנפשות", "קאתי", "רוצח", "הוא", "וניתן", "להצילו", "בנפשו", "ואי", "מספקא", "לך", "מילתא", "כליליא", "יהי", "בעיניך", "כגנב", "ולא", "ניתן", "להצילו", "בנפשו"]
def paragraph2 : List String := ["מיתיבי", "(איוב", "ג,", "ט)", "יחשכו", "כוכבי", "נשפו", "יקו", "לאור", "ואין", "ואל", "יראה", "בעפעפי", "שחר", "מדקאמר", "יקו", "לאור", "ואין", "אלמא", "אור", "יממא", "הוא", "התם", "מילט", "הוא", "דקא", "לייט", "ליה", "איוב", "למזליה", "אמר", "יהא", "רעוא", "דליצפיה", "הך", "גברא", "לנהורא", "ולא", "לישכחיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev save4400 (certain : Bool) : Bool := certain

theorem textualCase  :
    ((words.drop 12).take 5 = ["אי", "פשיטא", "לך", "מילתא", "כנהורא"]) ∧
    (save4400 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 59).take 4 = ["מילט", "הוא", "דקא", "לייט"]) ∧
    (save4400 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeDayOrLikeNight
