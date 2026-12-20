import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:23, 5b:30. Under the offered reading the second clause explains the first by a prior act. For the order quoted, this reverses the strictly sequential reading and fits the order in the second tradition. In the sequence introduced by Rav Ami, the traveler might become despondent after failing to see the expected image. Only the opportunity for that particular alarm is modeled. No prediction of a safe return follows. -/
namespace Talmud.OrderAndSignsInKeritot
open Catalog

def paragraph23 : List String := ["והכתיב", "ויצק", "ולבסוף", "וימשח", "ה\"ק", "מה", "טעם", "ויצק", "משום", "וימשח", "אותו", "לקדשו"]
def paragraph30 : List String := ["האי", "מאן", "דבעי", "ניפוק", "באורחא", "ובעי", "דנידע", "אי", "הדר", "לביתיה", "ניעול", "ניקום", "בביתא", "דבהתא", "אם", "חזי"]
def context5bp22 : List String := ["תנאי", "היא", "איכא", "למאן", "דאמר", "משיחה", "עדיפא", "ואיכא", "למאן", "דאמר", "יציקה", "עדיפא", "מאי", "טעמא", "דמ\"ד", "יציקה", "עדיפא", "שנאמר", "(ויקרא", "ח,", "יב)", "ויצק", "משמן", "המשחה", "על", "ראש", "אהרן", "ומאן", "דאמר", "משיחה", "עדיפא", "קסבר", "שכן", "נתרבה", "אצל", "כלי", "שרת"]
def context5bp28 : List String := ["אמר", "רב", "אמי", "האי", "מאן", "דבעי", "לידע", "אי", "משכא", "שתא", "אי", "לא", "מייתי", "שרגא", "בהלין", "עשרה", "יומין", "דבין", "ריש", "שתא", "ליומא", "דכיפורי", "וניתלי", "בביתא", "דלא", "נשיב", "זיקא", "אי", "משיך", "נהוריה", "נידע", "דמסיק", "שתיה"]
def context5bp21 : List String := ["ת\"ר", "מושחין", "את", "המלכים", "כמין", "נזר", "ואת", "הכהנים", "כמין", "כי", "אמר", "רב", "מנשיה", "כמין", "כי", "יוני", "תני", "חדא", "בתחלה", "מציק", "שמן", "על", "ראשו", "ואחר", "כך", "נותן", "לו", "שמן", "בין", "ריסי", "עיניו", "ותני", "אחריתי", "בתחלה", "נותן", "לו", "שמן", "בין", "ריסי", "עיניו", "ואחר", "כך", "מציק", "לו", "שמן", "על", "ראשו"]
def context6ap1 : List String := ["בבואה", "לבבואה", "דבבואה", "נידע", "דאתי", "לביתיה", "ולאו", "מילתא", "היא", "דילמא", "חלשא", "דעתיה", "ומתרע", "מזליה"]
def words : List String := paragraph23 ++ paragraph30

def firstActPour (listsPourFirst explainsEarlier : Bool) :=
  listsPourFirst != explainsEarlier
def alarm (consult sees : Bool) := consult && !sees

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context5bp22.drop 24).take 3 = ["על", "ראש", "אהרן"]) else
  if p = «rav-ami-keritot» then decide ((context5bp28.drop 0).take 3 = ["אמר", "רב", "אמי"]) else
  false

theorem reason (r : Bool) :
    (inPassage «aaron» = true ∧
     (context5bp21.drop 33).take 7 = ["בתחלה", "נותן", "לו", "שמן", "בין", "ריסי", "עיניו"] ∧
     (words.drop 0).take 4 = ["והכתיב", "ויצק", "ולבסוף", "וימשח"] ∧
     (words.drop 5).take 7 = ["מה", "טעם", "ויצק", "משום", "וימשח", "אותו", "לקדשו"]) ∧
    (firstActPour true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem warning (c s : Bool) :
    (inPassage «rav-ami-keritot» = true ∧
     (context6ap1.drop 0).take 6 = ["בבואה", "לבבואה", "דבבואה", "נידע", "דאתי", "לביתיה"] ∧
     (context6ap1.drop 6).take 6 = ["ולאו", "מילתא", "היא", "דילמא", "חלשא", "דעתיה"] ∧
     (words.drop 12).take 5 = ["האי", "מאן", "דבעי", "ניפוק", "באורחא"] ∧
     (words.drop 22).take 6 = ["ניעול", "ניקום", "בביתא", "דבהתא", "אם", "חזי"]) ∧
    (alarm c s ≠ alarm false s ↔ c = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.OrderAndSignsInKeritot
