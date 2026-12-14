import VerifiedTalmud.Catalog
/-! 95b:1–3. He realised he had passed the place where his fathers prayed without praying there. The flags mark passing the place and having prayed. God said: this righteous man came to my lodging place; shall he leave without lodging? The flags mark a righteous guest and his leaving without a night’s lodging. -/
namespace Talmud.JacobReturnsToPrayAtThePlace
open Catalog

def paragraph1 : List String := ["דכתיב", "(בראשית", "כח,", "י)", "ויצא", "יעקב", "מבאר", "שבע", "וילך", "חרנה", "וכתיב", "ויפגע", "במקום", "וילן", "שם", "כי", "בא", "השמש", "כי", "מטא", "לחרן", "אמר", "אפשר", "עברתי", "על", "מקום", "שהתפללו", "בו", "אבותי", "ואני", "לא", "התפללתי", "בו", "בעי", "למיהדר", "כיון", "דהרהר", "בדעתיה", "למיהדר", "קפצה", "ליה", "ארעא", "מיד", "ויפגע", "במקום"]
def paragraph2 : List String := ["דבר", "אחר", "אין", "פגיעה", "אלא", "תפלה", "שנאמר", "(ירמיהו", "ז,", "טז)", "ואתה", "אל", "תתפלל", "בעד", "העם", "הזה", "ואל", "תשא", "בעדם", "רנה", "ותפלה", "ואל", "תפגע", "בי"]
def paragraph3 : List String := ["וילן", "שם", "כי", "בא", "השמש", "בתר", "דצלי", "בעי", "למיהדר", "אמר", "הקב\"ה", "צדיק", "זה", "בא", "לבית", "מלוני", "יפטר", "בלא", "לינה", "מיד", "בא", "השמש", "והיינו", "דכתיב", "ויזרח", "לו", "השמש", "וכי", "לו", "בלבד", "זרחה", "והלא", "לכל", "העולם", "כולו", "זרחה", "אלא", "א\"ר", "יצחק", "שמש", "שבא", "בעבורו", "זרחה", "בעבורו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev returnsToPray (passedPlace prayed : Bool) := passedPlace && !prayed
abbrev sunSetsEarly (guestRighteous leavingUnlodged : Bool) := guestRighteous && leavingUnlodged

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 5).take 1 = ["יעקב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 22).take 11 = ["אפשר", "עברתי", "על", "מקום", "שהתפללו", "בו", "אבותי", "ואני", "לא", "התפללתי", "בו"]) ∧
    (returnsToPray true false = true ∧ returnsToPray p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 80).take 8 = ["צדיק", "זה", "בא", "לבית", "מלוני", "יפטר", "בלא", "לינה"]) ∧
    (sunSetsEarly true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.JacobReturnsToPrayAtThePlace
