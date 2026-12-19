import VerifiedTalmud.Catalog
/-! 15a:3–11. In Ulla’s argument about divorce, compare the cases of sexual assault and defamation. One objection cites combined sanctions, the other a physical act. Even when both analogies are proposed, neither creates surplus language if both objections hold. The same clause can govern a subsequent act within its own case. The later appeal by Rava and Rabbi Yoḥanan to “all his days” supplies an independent argument, without assuming the disputed analogy. -/
namespace Talmud.TwoRoutesToALaterObligation
open Catalog

def paragraph3 : List String := ["אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה", "אמאי", "לא", "תעשה", "שקדמו", "עשה", "הוא", "ולילקי"]
def paragraph4 : List String := ["אמר", "עולא", "לא", "יאמר", "לו", "תהיה", "לאשה", "באונס", "וליגמר", "ממוציא", "שם", "רע", "ומה", "מוציא", "שם", "רע", "שלא", "עשה", "מעשה", "אמר", "רחמנא", "(דברים", "כב,", "יט)", "ולו", "תהיה", "לאשה", "אונס", "לא", "כל", "שכן"]
def paragraph5 : List String := ["(למה", "נאמר)", "אם", "אינו", "ענין", "לפניו", "תנהו", "ענין", "לאחריו", "שאם", "גירש", "יחזיר"]
def paragraph6 : List String := ["ואכתי", "אונס", "ממוציא", "שם", "רע", "לא", "גמר", "דאיכא", "למיפרך", "מה", "למוציא", "שם", "רע", "שכן", "לוקה", "ומשלם"]
def paragraph7 : List String := ["אלא", "לא", "יאמר", "לו", "תהיה", "לאשה", "במוציא", "שם", "רע", "וליגמר", "מאונס", "ומה", "אונס", "שאינו", "לוקה", "ומשלם", "אמר", "רחמנא", "ולו", "תהיה", "לאשה", "מוציא", "שם", "רע", "לא", "כל", "שכן", "ולמה", "נאמר", "אם", "אינו", "ענין", "למוציא", "שם", "רע", "תנהו", "ענין", "לאונס", "אם", "אינו", "ענין", "לפניו", "תנהו", "ענין", "לאחריו"]
def paragraph8 : List String := ["ומוציא", "שם", "רע", "מאונס", "נמי", "לא", "גמר", "דאיכא", "למיפרך", "מה", "לאונס", "שכן", "עשה", "מעשה"]
def paragraph9 : List String := ["אלא", "לא", "יאמר", "לו", "תהיה", "לאשה", "במוציא", "שם", "רע", "שהרי", "אשתו", "היא", "למה", "נאמר", "אם", "אינו", "ענין", "למוציא", "שם", "רע", "תנהו", "ענין", "לאונס", "ואם", "אינו", "ענין", "לפניו", "תנהו", "ענין", "לאחריו"]
def paragraph10 : List String := ["ואימא", "ואם", "אינו", "ענין", "לפניו", "דמוציא", "שם", "רע", "תנהו", "ענין", "לאחריו", "דידיה", "דלא", "לקי"]
def paragraph11 : List String := ["אין", "הכי", "נמי", "ואתי", "אונס", "וגמר", "מיניה", "במאי", "גמר", "מיניה", "אי", "בקל", "וחומר", "אי", "במה", "מצינו", "איכא", "למיפרך", "(כדפרכינן)", "מה", "למוציא", "שם", "רע", "שכן", "לא", "עשה", "מעשה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context15ap4 : List String := ["אמר", "עולא", "לא", "יאמר", "לו", "תהיה", "לאשה", "באונס", "וליגמר", "ממוציא", "שם", "רע", "ומה", "מוציא", "שם", "רע", "שלא", "עשה", "מעשה", "אמר", "רחמנא", "(דברים", "כב,", "יט)", "ולו", "תהיה", "לאשה", "אונס", "לא", "כל", "שכן"]
def context15ap12 : List String := ["אלא", "אמר", "רבא", "כל", "ימיו", "בעמוד", "והחזר", "וכן", "כי", "אתא", "רבין", "א\"ר", "יוחנן", "כל", "ימיו", "בעמוד", "והחזר"]
def surplus (canDerive objection : Bool) := canDerive && !objection
def later (spare localUse independent : Bool) := (spare && !localUse) || independent
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context15ap4.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rava» then decide ((context15ap12.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context15ap12.drop 11).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (sanctions act : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 3).take 9 = ["מחזיר", "ואינו", "לוקה", "אמאי", "לא", "תעשה", "שקדמו", "עשה", "הוא"] ∧
     (words.drop 13).take 2 = ["אמר", "עולא"] ∧
     (words.drop 21).take 4 = ["וליגמר", "ממוציא", "שם", "רע"] ∧
     (words.drop 46).take 7 = ["אם", "אינו", "ענין", "לפניו", "תנהו", "ענין", "לאחריו"] ∧
     (words.drop 65).take 7 = ["מה", "למוציא", "שם", "רע", "שכן", "לוקה", "ומשלם"] ∧
     (words.drop 81).take 2 = ["וליגמר", "מאונס"] ∧
     (words.drop 126).take 5 = ["מה", "לאונס", "שכן", "עשה", "מעשה"]) ∧
    ((surplus true sanctions || surplus true act) = false ↔ sanctions = true ∧ act = true) := by
  refine ⟨by decide, ?_⟩
  cases sanctions <;> cases act <;> decide

theorem consequence (localUse : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 140).take 3 = ["שהרי", "אשתו", "היא"] ∧
     (words.drop 145).take 9 = ["אם", "אינו", "ענין", "למוציא", "שם", "רע", "תנהו", "ענין", "לאונס"] ∧
     (words.drop 169).take 6 = ["תנהו", "ענין", "לאחריו", "דידיה", "דלא", "לקי"] ∧
     (words.drop 185).take 8 = ["אי", "בקל", "וחומר", "אי", "במה", "מצינו", "איכא", "למיפרך"]) ∧
    (((context15ap12.drop 3).take 4 = ["כל", "ימיו", "בעמוד", "והחזר"]) ∧ ((later true localUse false ≠ later true localUse true) ↔ localUse = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases localUse <;> decide

end Talmud.TwoRoutesToALaterObligation
