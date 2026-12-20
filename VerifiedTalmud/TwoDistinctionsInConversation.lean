import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20b:3, 20b:12. Represent the report in Yoḥanan ben Dahavai’s name as a restriction and Ema Shalom’s account as a permitted exchange. Their compatibility turns on scope. The model makes no claim about the physical effects mentioned in the narrative. Rabbi Shmuel bar Naḥmani cites Rabbi Yonatan. Apply the distinction between invitation and explicit demand. Classify the invitation separately from the manner censured above, without inferring anything about descendants. -/
namespace Talmud.TwoDistinctionsInConversation
open Catalog

def paragraph3 : List String := ["לא", "קשיא", "הא", "במילי", "דתשמיש", "הא", "במילי", "אחרנייתא"]
def paragraph12 : List String := ["ההיא", "דמרציא", "ארצויי:"]
def context20ap14 : List String := ["ורמינהו", "שאלו", "את", "אימא", "שלום", "מפני", "מה"]
def context20ap13 : List String := ["אמר", "רבי", "יוחנן", "בן", "דהבאי", "ארבעה", "דברים", "סחו", "לי", "מלאכי", "השרת", "חיגרין", "מפני", "מה", "הויין", "מפני", "שהופכים", "את", "שולחנם", "אילמים", "מפני", "מה", "הויין", "מפני", "שמנשקים", "על", "אותו", "מקום", "חרשים", "מפני", "מה", "הויין", "מפני", "שמספרים", "בשעת", "תשמיש", "סומין", "מפני", "מה", "הויין", "מפני", "שמסתכלים", "באותו", "מקום"]
def context20bp2 : List String := ["ואמרתי", "לו", "מה", "טעם", "ואמר", "לי", "כדי", "שלא", "אתן", "את", "עיני", "באשה", "אחרת", "ונמצאו", "בניו", "באין", "לידי", "ממזרות"]
def context20bp10 : List String := ["איני", "והאמר", "רבי", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "כל", "אדם", "שאשתו", "תובעתו", "הויין", "לו", "בנים", "שאפילו", "בדורו", "של", "משה", "רבינו", "לא", "היו", "כמותם", "שנאמר", "הבו", "לכם", "אנשים", "חכמים", "ונבונים", "וכתיב", "ואקח", "את", "ראשי", "שבטיכם", "ולא", "כתיב", "נבונים"]
def context20bp11 : List String := ["וכתיב", "יששכר", "חמור", "גרם", "וכתיב", "מבני", "יששכר", "יודעי", "בינה", "לעתים"]
def context20bp9 : List String := ["בני", "אימה", "בני", "אנוסה", "בני", "שנואה", "בני", "נידוי", "בני", "תמורה", "בני", "מריבה", "בני", "שכרות", "בני", "גרושת", "הלב", "בני", "ערבוביא", "בני", "חצופה"]
def words : List String := paragraph3 ++ paragraph12

def conflict (praised censured sameKind : Bool) := praised && censured && sameKind

def inPassage (p : Person) : Bool :=
  if p = «ema-shalom» then decide ((context20ap14.drop 1).take 4 = ["שאלו", "את", "אימא", "שלום"]) else
  if p = «yohanan-b-dahavai» then decide ((context20ap13.drop 0).take 5 = ["אמר", "רבי", "יוחנן", "בן", "דהבאי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((context20bp10.drop 2).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((context20bp10.drop 6).take 3 = ["אמר", "רבי", "יונתן"]) else
  if p = «issachar» then decide ((context20bp11.drop 5).take 2 = ["מבני", "יששכר"]) else
  false

theorem subject (a b : Bool) :
    (inPassage «ema-shalom» = true ∧
     inPassage «yohanan-b-dahavai» = true ∧
     (context20bp2.drop 0).take 4 = ["ואמרתי", "לו", "מה", "טעם"] ∧
     (words.drop 2).take 6 = ["הא", "במילי", "דתשמיש", "הא", "במילי", "אחרנייתא"]) ∧
    (conflict true true (a == b) = false ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem manner (p c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     inPassage «issachar» = true ∧
     (context20bp9.drop 19).take 2 = ["בני", "חצופה"] ∧
     (words.drop 8).take 3 = ["ההיא", "דמרציא", "ארצויי:"]) ∧
    (conflict p c false ≠ conflict p c true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoDistinctionsInConversation
