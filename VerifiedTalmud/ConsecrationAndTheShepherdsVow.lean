import VerifiedTalmud.Catalog
/-! 4b:13. Use Rabbi Yaakov’s point that an act of dedication is commanded together with Rabbi Yosei’s point that sanctity already attaches. The question tests the scope of the same expression in two passages. Under the single-use explanation compare the proposed analogy with the phrase’s use in Shimon HaTzaddik’s praise of the shepherd’s motive. This models the use of the words, without passing judgment on other vows. -/
namespace Talmud.ConsecrationAndTheShepherdsVow
open Catalog

def words : List String := ["גבי", "נזיר", "נמי", "הכתיב", "(במדבר", "ו,", "ב)", "לה'"]
def context4bp12 : List String := ["ור'", "יוסי", "אמר", "לך", "נהי", "דמצוה", "להקדישו", "אי", "לא", "מקדיש", "ליה", "מי", "לא", "קדוש"]
def context4bp11 : List String := ["ור'", "יעקב", "אמר", "לך", "בכור", "נמי", "מתפיסו", "בנדר", "הוא", "דתניא", "של", "בית", "רבינו", "אמרו", "מנין", "לנולד", "לו", "בכור", "בתוך", "עדרו", "שמצוה", "עליו", "להקדישו", "שנאמר", "(דברים", "טו,", "יט)", "הזכר", "תקדיש"]
def context4bp14 : List String := ["ההוא", "מיבעי", "ליה", "לכדתניא", "אמר", "שמעון", "הצדיק", "מימי", "לא", "אכלתי", "אשם", "נזיר", "טמא", "חוץ", "מאדם", "אחד", "שבא", "אלי", "מן", "הדרום", "יפה", "עינים", "וטוב", "רואי", "וקווצותיו", "סדורות", "לו", "תלתלים", "אמרתי", "לו", "בני", "מה", "ראית", "לשחת", "שער", "נאה", "זה"]
def context4bp8 : List String := ["לא", "דכולי", "עלמא", "בעינן", "דבר", "הנידר", "ושאני", "גבי", "בכור", "דכתיב", "ביה", "(במדבר", "ל,", "ג)", "לה'", "לרבות", "את", "הבכור"]
def context4bp16 : List String := ["עמדתי", "ונשקתיו", "על", "ראשו", "אמרתי", "לו", "כמותך", "ירבו", "נזירים", "בישראל", "עליך", "הכתוב", "אומר", "(במדבר", "ו,", "ב)", "איש", "כי", "יפליא", "לנדור", "נדר", "נזיר", "להזיר", "לה'"]


def sacred (automatic declared : Bool) := automatic || declared
def freeForAnalogy (neededElsewhere : Bool) := !neededElsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context4bp12.drop 1).take 6 = ["יוסי", "אמר", "לך", "נהי", "דמצוה", "להקדישו"]) else
  if p = «rabbi-yaakov-b-qorshai» then decide ((context4bp11.drop 1).take 7 = ["יעקב", "אמר", "לך", "בכור", "נמי", "מתפיסו", "בנדר"]) else
  if p = «shimon-hatzaddik» then decide ((context4bp14.drop 4).take 3 = ["אמר", "שמעון", "הצדיק"]) else
  false

theorem declaration (automatic : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (context4bp8.drop 6).take 3 = ["ושאני", "גבי", "בכור"] ∧
     (words.drop 0).take 4 = ["גבי", "נזיר", "נמי", "הכתיב"]) ∧
    (sacred automatic true ≠ sacred automatic false ↔ automatic = false) := by
  refine ⟨by decide, ?_⟩
  cases automatic <;> decide

theorem purpose (used analogy : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (context4bp16.drop 6).take 4 = ["כמותך", "ירבו", "נזירים", "בישראל"] ∧
     (words.drop 3).take 1 = ["הכתיב"] ∧
     (words.drop 7).take 1 = ["לה'"]) ∧
    ((freeForAnalogy used && analogy) ≠ analogy ↔ used = true ∧ analogy = true) := by
  refine ⟨by decide, ?_⟩
  cases used <;> cases analogy <;> decide

end Talmud.ConsecrationAndTheShepherdsVow
