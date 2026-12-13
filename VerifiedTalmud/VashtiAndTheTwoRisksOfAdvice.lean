import VerifiedTalmud.Catalog
/-! 12b:5–7. The sages foresee regret once the wine wears off and an affront to royal authority. Model only the two answers they consider before referring the question elsewhere. If switching answers changes the assessment, exactly one concern is present. With both concerns present no switch between the two answers suffices. The reference to Moab is collective. -/
namespace Talmud.VashtiAndTheTwoRisksOfAdvice
open Catalog

def paragraph5 : List String := ["ותמאן", "המלכה", "ושתי", "מכדי", "פריצתא", "הואי", "דאמר", "מר", "שניהן", "לדבר", "עבירה", "נתכוונו", "מ\"ט", "לא", "אתאי", "א\"ר", "יוסי", "בר", "חנינא", "מלמד", "שפרחה", "בה", "צרעת", "במתניתא", "תנא", "[בא", "גבריאל", "ועשה", "לה", "זנב]"]
def paragraph6 : List String := ["ויקצף", "המלך", "מאד", "אמאי", "דלקה", "ביה", "כולי", "האי", "אמר", "רבא", "שלחה", "ליה", "בר", "אהורייריה", "דאבא", "אבא", "לקבל", "אלפא", "חמרא", "שתי", "ולא", "רוי", "וההוא", "גברא", "אשתטי", "בחמריה", "מיד", "וחמתו", "בערה", "בו"]
def paragraph7 : List String := ["ויאמר", "המלך", "לחכמים", "מאן", "חכמים", "רבנן", "יודעי", "העתים", "שיודעין", "לעבר", "שנים", "ולקבוע", "חדשים", "אמר", "להו", "דיינוה", "לי", "אמרו", "היכי", "נעביד", "נימא", "ליה", "קטלה", "למחר", "פסיק", "ליה", "חמריה", "ובעי", "לה", "מינן", "נימא", "ליה", "שבקה", "קא", "מזלזלה", "במלכותא", "אמרו", "לו", "מיום", "שחרב", "בית", "המקדש", "וגלינו", "מארצנו", "ניטלה", "עצה", "ממנו", "ואין", "אנו", "יודעין", "לדון", "דיני", "נפשות", "זיל", "לגבי", "עמון", "ומואב", "דיתבי", "בדוכתייהו", "כחמרא", "דיתיב", "על", "דורדייה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def risk (severe regret affront : Bool) := if severe then regret else affront

def inPassage (p : Person) : Bool :=
  if p = «vashti» then decide ((words.drop 2).take 1 = ["ושתי"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 16).take 3 = ["יוסי", "בר", "חנינא"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["רבא"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «vashti» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ותמאן", "המלכה", "ושתי"] ∧
     (words.drop 80).take 3 = ["נימא", "ליה", "קטלה"] ∧
     (words.drop 90).take 3 = ["נימא", "ליה", "שבקה"]) ∧
    ((risk true r a = true ∧ risk false r a = true) ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (s r a : Bool) :
    (inPassage «vashti» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 83).take 4 = ["למחר", "פסיק", "ליה", "חמריה"] ∧
     (words.drop 93).take 3 = ["קא", "מזלזלה", "במלכותא"] ∧
     (words.drop 113).take 4 = ["זיל", "לגבי", "עמון", "ומואב"]) ∧
    (risk s r a ≠ risk (!s) r a ↔ r ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> cases a <;> decide

end Talmud.VashtiAndTheTwoRisksOfAdvice
