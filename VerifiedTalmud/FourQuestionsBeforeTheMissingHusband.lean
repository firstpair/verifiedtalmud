import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:2, 87b:9, 87b:10, 87b:11, 87b:12. Starting with Rav Yehuda of Diskarta’s question to Rava, pair the treatment of deceased children and of a child from the first husband with the levirate and teruma rules. Each pairing occurs once. Given that the report of death fails, test the completed second marriage as the additional condition for the two departures and two documents in the opening ruling. Assume full restitution from the sums received. Compare with Rabbi Yosei’s following position retaining a claim on the first husband’s assets. Compare the initial denial to both men with the following reservation to the first husband. Assume the woman has earned something. The opening prescription requires release from both lines. In the next opinion the first husband’s brother can release the co-wife by either of the listed acts. Restrict this test to the additional effect on the co-wife. -/
namespace Talmud.FourQuestionsBeforeTheMissingHusband
open Catalog

def paragraph2 : List String := ["סימ\"ן", "אמר", "ליה", "לא", "נעש\"ה", "מעשי\"ה", "במית\"ה", "נעש\"ה", "ולא", "נעשה", "בולד", "יבם", "ותרומה", "יבום", "ותרומה", "סימ\"ן:"]
def paragraph9 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעליך", "וניסת", "ואח\"כ", "בא", "בעלה", "תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"]
def paragraph10 : List String := ["ואין", "לה", "כתובה", "ולא", "פירות", "ולא", "מזונות", "ולא", "בלאות", "לא", "על", "זה", "ולא", "על", "זה", "ואם", "נטלה", "מזה", "ומזה", "תחזיר"]
def paragraph11 : List String := ["והולד", "ממזר", "מזה", "ומזה", "ולא", "זה", "וזה", "מטמא", "לה", "ולא", "זה", "וזה", "זכאים", "לא", "במציאתה", "ולא", "במעשה", "ידיה", "ולא", "בהפרת", "נדריה"]
def paragraph12 : List String := ["היתה", "בת", "ישראל", "נפסלה", "מן", "הכהונה", "ובת", "לוי", "מן", "המעשר", "ובת", "כהן", "מן", "התרומה", "ואין", "יורשין", "של", "זה", "ויורשין", "של", "זה", "יורשין", "את", "כתובתה", "ואם", "מתו", "אחיו", "של", "זה", "ואחיו", "של", "זה", "חולצין", "ולא", "מייבמין"]
def context87bp3 : List String := ["אמר", "ליה", "רב", "יהודה", "מדאסקרתא", "לרבא", "לא", "נעשה", "מתים", "כחיים", "לענין", "יבום", "מקל", "וחומר", "ומה", "במקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "לא", "עשה", "מתים", "כחיים", "מקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום", "אינו", "דין", "שלא", "נעשה", "מתים", "כחיים"]
def context87bp5 : List String := ["ונעשה", "מתים", "כחיים", "לענין", "תרומה", "מק\"ו", "ומה", "במקום", "שלא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוטרה", "מן", "הייבום", "עשה", "מתים", "כחיים", "מקום", "שעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לפוסלה", "מן", "התרומה", "אינו", "דין", "שנעשה", "מתים", "כחיים", "ת\"ל", "(ויקרא", "כב,", "יג)", "וזרע", "אין", "לה", "והא", "אין", "לה"]
def context87bp6 : List String := ["ונעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לענין", "יבום", "מק\"ו", "ומה", "במקום", "שלא", "עשה", "מתים", "כחיים", "לענין", "תרומה", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "מקום", "שעשה", "מתים", "כחיים", "לענין", "יבום", "אינו", "דין", "שנעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "ת\"ל", "(דברים", "כה,", "ה)", "ובן", "אין", "לו", "והא", "אין", "לו"]
def context87bp7 : List String := ["ולא", "נעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לתרומה", "מק\"ו", "מה", "במקום", "שעשה", "מתים", "כחיים", "לפוטרה", "מן", "הייבום", "לא", "עשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "מקום", "שלא", "עשה", "מתים", "כחיים", "לענין", "תרומה", "אינו", "דין", "שלא", "נעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "תלמוד", "לומר", "אין", "לה", "והא", "יש", "לה:"]
def context87bp13 : List String := ["ר'", "יוסי", "אומר", "כתובתה", "על", "נכסי", "בעלה", "הראשון", "רבי", "אלעזר", "אומר", "הראשון", "זכאי", "במציאתה", "ובמעשה", "ידיה", "ובהפרת", "נדריה", "רבי", "שמעון", "אומר", "ביאתה", "או", "חליצתה", "מאחיו", "של", "ראשון", "פוטרת", "צרתה", "ואין", "הולד", "ממנו", "ממזר"]
def words : List String := paragraph2 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

inductive Topic where
  | death | child
  deriving DecidableEq
inductive Rule where
  | levirate | teruma
  deriving DecidableEq
def order := [(Topic.death,Rule.levirate),(.death,.teruma),(.child,.levirate),(.child,.teruma)]
def twoDepartures (deathConfirmed newMarriage : Bool) := !deathConfirmed && newMarriage

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((context87bp3.drop 2).take 3 = ["רב", "יהודה", "מדאסקרתא"]) else
  if p = «rava» then decide ((context87bp3.drop 5).take 1 = ["לרבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context87bp13.drop 1).take 2 = ["יוסי", "אומר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context87bp13.drop 8).take 3 = ["רבי", "אלעזר", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((context87bp13.drop 18).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem mnemonic (t : Topic) (r : Rule) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rava» = true ∧
     (context87bp5.drop 0).take 5 = ["ונעשה", "מתים", "כחיים", "לענין", "תרומה"] ∧
     (context87bp6.drop 0).take 9 = ["ונעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לענין", "יבום"] ∧
     (context87bp7.drop 0).take 9 = ["ולא", "נעשה", "ולד", "מן", "הראשון", "כולד", "מן", "השני", "לתרומה"] ∧
     (words.drop 6).take 9 = ["במית\"ה", "נעש\"ה", "ולא", "נעשה", "בולד", "יבם", "ותרומה", "יבום", "ותרומה"]) ∧
    (order.Nodup ∧ order.length = 4 ∧ (t, r) ∈ order) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem returnOfTheHusband (confirmed married : Bool) :
    ((words.drop 27).take 11 = ["וניסת", "ואח\"כ", "בא", "בעלה", "תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"]) ∧
    (twoDepartures confirmed married = true ↔ confirmed = false ∧ married = true) := by
  refine ⟨by decide, ?_⟩
  cases confirmed <;> cases married <;> decide

theorem restitution (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 5 = ["ואם", "נטלה", "מזה", "ומזה", "תחזיר"]) ∧
    (a + b - (a + b) ≠ a ↔ 0 < a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem firstHusband (earned first : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 67).take 9 = ["ולא", "זה", "וזה", "זכאים", "לא", "במציאתה", "ולא", "במעשה", "ידיה"]) ∧
    ((earned && first) ≠ false ↔ earned = true ∧ first = true) := by
  refine ⟨by decide, ?_⟩
  cases earned <;> cases first <;> decide

theorem releaseOfCoWife (first release marriage : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 105).take 9 = ["אחיו", "של", "זה", "ואחיו", "של", "זה", "חולצין", "ולא", "מייבמין"]) ∧
    ((first && (release || marriage)) = true ↔ first = true ∧ (release = true ∨ marriage = true)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases release <;> cases marriage <;> decide

end Talmud.FourQuestionsBeforeTheMissingHusband
