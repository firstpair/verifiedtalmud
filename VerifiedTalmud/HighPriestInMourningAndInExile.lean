import VerifiedTalmud.Catalog
/-! 18a:8, 18a:13–14. Assign the intervening official to consoling others and the raised seat to the meal. The remaining case is the High Priest receiving condolences and answering the people. Contrast the inclusive refuge rule with exile conditioned on an available return. For the High Priest himself the absence of return is precisely the proposed ground for exemption that the passage rejects. -/
namespace Talmud.HighPriestInMourningAndInExile
open Catalog

def paragraph8 : List String := ["וכשהוא", "מנחם", "אחרים", "דרך", "כל", "העם", "עוברין", "בזה", "אחר", "זה", "והממונה", "ממצעו", "בינו", "לבין", "העם", "וכשהוא", "מתנחם", "מאחרים", "כל", "העם", "אומרים", "לו", "אנו", "כפרתך", "והוא", "אומר", "להן", "תתברכו", "מן", "השמים", "וכשמברין", "אותו", "כל", "העם", "מסובין", "על", "הארץ", "והוא", "מיסב", "על", "הספסל"]
def paragraph13 : List String := ["במזיד", "נהרג", "פשיטא", "בשוגג", "גולה", "איצטריכא", "ליה"]
def paragraph14 : List String := ["הא", "נמי", "פשיטא", "איצטריך", "ס\"ד", "אמינא", "הואיל", "וכתיב", "(במדבר", "לה,", "כה)", "וישב", "בה", "עד", "מות", "הכהן", "הגדול", "אימא", "כל", "דאית", "ליה", "תקנתא", "בחזרה", "ליגלי", "דלית", "ליה", "תקנתא", "בחזרה", "לא", "ליגלי", "דתנן"]
def context18ap12 : List String := ["אלא", "איידי", "דקא", "בעי", "למיתני", "מלך", "לא", "דן", "ולא", "דנין", "אותו", "תנא", "נמי", "כה\"ג", "דן", "ודנין", "ואי", "בעית", "אימא", "הא", "קמ\"ל", "כדתניא", "כהן", "גדול", "שהרג", "את", "הנפש", "במזיד", "נהרג", "בשוגג", "גולה", "ועובר", "על", "עשה", "ועל", "לא", "תעשה", "והרי", "הוא", "כהדיוט", "לכל", "דבריו"]
def context18bp1 : List String := ["ההורג", "כהן", "גדול", "או", "כהן", "גדול", "שהרג", "את", "הנפש", "אינו", "יוצא", "משם", "לעולם", "אימא", "לא", "ליגלי", "קמ\"ל", "ואימא", "הכי", "נמי", "אמר", "קרא", "(דברים", "יט,", "ג)", "לנוס", "שמה", "כל", "רוצח", "אפי'", "כ\"ג", "במשמע:"]
def words : List String := paragraph8 ++ paragraph13 ++ paragraph14

inductive Role where
  | consoling | receiving | meal
  deriving DecidableEq
def separated (r : Role) := decide (r = .consoling)
def elevated (r : Role) := decide (r = .meal)
def refuge (inadvertent canReturn restrictToReturn : Bool) :=
  inadvertent && (!restrictToReturn || canReturn)

theorem threeScenes (r : Role) :
    ((words.drop 10).take 5 = ["והממונה", "ממצעו", "בינו", "לבין", "העם"] ∧
     (words.drop 24).take 6 = ["והוא", "אומר", "להן", "תתברכו", "מן", "השמים"] ∧
     (words.drop 37).take 4 = ["והוא", "מיסב", "על", "הספסל"]) ∧
    ((separated r = false ∧ elevated r = false) ↔ r = .receiving) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem noReturn (i r : Bool) :
    ((context18ap12.drop 22).take 9 = ["כהן", "גדול", "שהרג", "את", "הנפש", "במזיד", "נהרג", "בשוגג", "גולה"] ∧
     (context18bp1.drop 9).take 4 = ["אינו", "יוצא", "משם", "לעולם"] ∧
     (context18bp1.drop 25).take 4 = ["לנוס", "שמה", "כל", "רוצח"] ∧
     (words.drop 44).take 4 = ["בשוגג", "גולה", "איצטריכא", "ליה"] ∧
     (words.drop 72).take 6 = ["דלית", "ליה", "תקנתא", "בחזרה", "לא", "ליגלי"]) ∧
    (refuge i r false ≠ refuge i r true ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

end Talmud.HighPriestInMourningAndInExile
