import VerifiedTalmud.Catalog
/-! 28b:4–6. The flag marks Rabbi Yehuda’s reading. He uses three verses: before its time, after its time and during it; Rabbi Shimon uses one for during its time. Plain Rabbi Yehuda and Rabbi Shimon of the Tannaitic dispute are taken to be Rabbi Yehuda bar Ilai and Rabbi Shimon bar Yoḥai. The flag marks the Passover in Egypt. It lasted one day, against seven for later generations. -/
namespace Talmud.ThreeVersesForLeaven
open Catalog

def paragraph4 : List String := ["מ\"ט", "דר'", "יהודה", "תלתא", "קראי", "כתיבי", "(שמות", "יג,", "ג)", "לא", "יאכל", "חמץ", "(שמות", "יב,", "כ)", "וכל", "מחמצת", "לא", "תאכלו", "(דברים", "טז,", "ג)", "לא", "תאכל", "עליו", "חמץ", "חד", "לפני", "זמנו", "וחד", "לאחר", "זמנו", "וחד", "לתוך", "זמנו"]
def paragraph5 : List String := ["ורבי", "שמעון", "חד", "לתוך", "זמנו", "וכל", "מחמצת", "מבעי", "ליה", "לכדתניא", "אין", "לי", "אלא", "שנתחמץ", "מאליו", "מחמת", "דבר", "אחר", "מנין", "תלמוד", "לומר", "כל", "מחמצת", "לא", "תאכלו"]
def paragraph6 : List String := ["לא", "יאכל", "חמץ", "מיבעי", "ליה", "לכדתניא", "רבי", "יוסי", "הגלילי", "אומר", "מנין", "לפסח", "מצרים", "שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד", "תלמוד", "לומר", "לא", "יאכל", "חמץ", "וסמיך", "ליה", "(שמות", "יג,", "ד)", "היום", "אתם", "יוצאים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev versesForTime (yehudaView : Bool) : Nat := if yehudaView then 3 else 1
abbrev leavenDays (egypt : Bool) : Nat := if egypt then 1 else 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["דר'", "יהודה", "תלתא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 3 = ["ורבי", "שמעון", "חד"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 66).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 26).take 9 = ["חד", "לפני", "זמנו", "וחד", "לאחר", "זמנו", "וחד", "לתוך", "זמנו"]) ∧
    (versesForTime true = 3 ∧ versesForTime false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 73).take 6 = ["שאין", "חימוצו", "נוהג", "אלא", "יום", "אחד"]) ∧
    (leavenDays true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVersesForLeaven
