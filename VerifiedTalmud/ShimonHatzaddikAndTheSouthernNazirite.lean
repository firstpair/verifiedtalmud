import VerifiedTalmud.Catalog
/-! 4b:14–17. The first flag marks an impure nazirite, the second a vow made for the sake of Heaven. He ate only that of one man from the south, whose intent was pure. The flag marks a naziriteship announced by an angel. Samson’s was announced by the angel, not vowed. -/
namespace Talmud.ShimonHatzaddikAndTheSouthernNazirite
open Catalog

def paragraph14 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "אמר", "שמעון", "הצדיק", "מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "חוץ", "מאדם", "אחד", "שבא", "אלי", "מן", "הדרום", "יפה", "עינים", "וטוב", "רואי", "וקווצותיו", "סדורות", "לו", "תלתלים", "אמרתי", "לו", "בני", "מה", "ראית", "לשחת", "שער", "נאה", "זה"]
def paragraph15 : List String := ["אמר", "לי", "רועה", "הייתי", "לאבי", "בעירי", "והלכתי", "לשאוב", "מים", "מן", "המעיין", "ונסתכלתי", "בבבואה", "שלי", "ופחז", "יצרי", "עלי", "וביקש", "לטורדני", "מן", "העולם", "אמרתי", "לו", "ריקה", "מפני", "מה", "אתה", "מתגאה", "בעולם", "שאינו", "שלך", "שסופך", "להיות", "רמה", "ותולע'", "העבודה", "שאגלחך", "לשמי'"]
def paragraph16 : List String := ["עמדתי", "ונשקתיו", "על", "ראשו", "אמרתי", "לו", "כמותך", "ירבו", "נזירים", "בישראל", "עליך", "הכתוב", "אומר", "(במדבר", "ו,", "ב)", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "לה'"]
def paragraph17 : List String := ["ושמשון", "לאו", "נזיר", "הוה", "והכתיב", "(שופטים", "יג,", "ה)", "כי", "נזיר", "אלהים", "יהיה", "הנער", "מן", "הבטן", "התם", "מלאך", "הוא", "דקאמר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev ateGuiltOffering (impureNazirite pureIntent : Bool) : Bool := impureNazirite && pureIntent
abbrev vowedNazirite (byAngel : Bool) : Bool := !byAngel

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 4).take 3 = ["אמר", "שמעון", "הצדיק"]) else
  if p = «samson» then decide ((words.drop 99).take 1 = ["ושמשון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «samson» = true ∧
     (words.drop 7).take 9 = ["מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "חוץ", "מאדם", "אחד"]) ∧
    (ateGuiltOffering true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «samson» = true ∧
     (words.drop 114).take 4 = ["התם", "מלאך", "הוא", "דקאמר"]) ∧
    (vowedNazirite a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShimonHatzaddikAndTheSouthernNazirite
