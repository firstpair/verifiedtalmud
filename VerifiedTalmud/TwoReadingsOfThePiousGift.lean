import VerifiedTalmud.Catalog
/-! 9b:4, 9b:11. The answer allows a nazirite gift like the shepherd’s on Shimon the Righteous’s account. Model the distinction attributed here to Rabbi Meir with exclusive categories of gift and ordinary vow. Assume fulfillment for the test of commendation. Take the proposed revision to praise giving and fulfilling. Relative to praising every fulfilled undertaking, the difference is exactly the fulfilled ordinary vow. -/
namespace Talmud.TwoReadingsOfThePiousGift
open Catalog

def paragraph4 : List String := ["הניחא", "נדבה", "דקרבנות", "נדבה", "דנזירות", "מאי", "איכא", "למימר", "סבר", "לה", "כשמעון", "הצדיק"]
def paragraph11 : List String := ["ואיבעית", "אימא"]
def context9bp1 : List String := ["כי", "קאמר", "רבי", "מאיר", "בנדר", "בנדבה", "לא", "קאמר", "והא", "קתני", "כנדבותם,", "נדר", "בנזיר", "ובקרבן", "תני", "נדב", "בנזיר", "ובקרבן"]
def context9bp6 : List String := ["אמר", "לי", "רועה", "הייתי", "לאבא", "בעירי", "הלכתי", "למלאות", "מים", "מן", "המעיין", "ונסתכלתי", "בבבואה", "שלי", "ופחז", "עלי", "יצרי", "ובקש", "לטורדני", "מן", "העולם", "אמרתי", "לו", "רשע", "למה", "אתה", "מתגאה", "בעולם", "שאינו", "שלך", "במי", "שהוא", "עתיד", "להיות", "רימה", "ותולעה", "העבודה", "שאגלחך", "לשמים"]
def context9bp7 : List String := ["מיד", "עמדתי", "ונשקתיו", "על", "ראשו.", "אמרתי", "לו", "בני", "כמוך", "ירבו", "גוזרי", "נזירות", "בישראל", "עליך", "הכתוב", "אומר", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "לה'"]
def context10ap1 : List String := ["אפילו", "תימא", "רבי", "יהודה", "כי", "אמר", "רבי", "יהודה", "בנדבה", "בנדר", "לא", "אמר"]
def context10ap2 : List String := ["והקתני", "טוב", "מזה", "ומזה", "נודר", "ומקיים", "תני", "נודב", "ומקיים"]
def words : List String := paragraph4 ++ paragraph11

def discouraged (vow : Bool) := vow
def commended (gift fulfilled : Bool) := gift && fulfilled

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 10).take 2 = ["כשמעון", "הצדיק"]) else
  if p = «rabbi-meir» then decide ((context9bp1.drop 2).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context10ap1.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem exceptional (g : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context9bp6.drop 36).take 3 = ["העבודה", "שאגלחך", "לשמים"] ∧
     (context9bp7.drop 8).take 5 = ["כמוך", "ירבו", "גוזרי", "נזירות", "בישראל"] ∧
     (words.drop 3).take 5 = ["נדבה", "דנזירות", "מאי", "איכא", "למימר"]) ∧
    (commended g true = true ↔ discouraged (!g) = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem otherReading (g f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context10ap2.drop 6).take 3 = ["תני", "נודב", "ומקיים"] ∧
     (words.drop 12).take 2 = ["ואיבעית", "אימא"]) ∧
    (commended g f ≠ f ↔ g = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases f <;> decide

end Talmud.TwoReadingsOfThePiousGift
