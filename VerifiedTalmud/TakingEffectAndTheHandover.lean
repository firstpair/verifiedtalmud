import VerifiedTalmud.Catalog
/-! 89a:5–8. Abaye allows Rabbi Yishmael’s view because a fixed interval can expire without a change of status. In the two general clauses distinguish accompanying the agents, with joint authority intact, from completed delivery and the problem of prior vows. Compress the opening cases by majority or loss of paternal authority. The list continues on the next side. Rabbi Yehuda adds a young daughter who returned after a marriage. Test when that extra history changes a case lacking the first two features. -/
namespace Talmud.TakingEffectAndTheHandover
open Catalog

def paragraph5 : List String := ["שלמו", "יומי", "ולא", "נתגרשה", "שלמו", "יומי", "ולא", "מיתנסבא"]
def paragraph6 : List String := ["זה", "הכלל", "דקתני", "גבי", "נערה", "המאורסה", "לאיתויי", "הלך", "האב", "עם", "שלוחי", "הבעל", "או", "שהלכו", "שלוחי", "האב", "עם", "שלוחי", "הבעל", "בנערה", "המאורסה", "דאביה", "ובעלה", "מפירין", "נדריה"]
def paragraph7 : List String := ["זה", "הכלל", "דקתני", "גבי", "ואלו", "נדרים", "לאיתויי", "מסר", "האב", "לשלוחי", "הבעל", "או", "שמסרו", "שלוחי", "האב", "לשלוחי", "הבעל", "שאין", "הבעל", "מיפר", "בקודמין"]
def paragraph8 : List String := ["מתני׳", "תשע", "נערות", "נדריהן", "קיימין", "בוגרת", "והיא", "יתומה", "נערה", "ובגרה", "והיא", "יתומה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context89ap4 : List String := ["אמר", "רב", "חסדא", "מתני'", "ר'", "עקיבא", "היא", "אביי", "אמר", "אפילו", "תימא", "רבי", "ישמעאל", "מתניתין", "תליא", "נפשה", "ביומי", "ברייתא", "תליא", "נפשה", "בנישואין"]
def context89bp1 : List String := ["נערה", "שלא", "בגרה", "והיא", "יתומה", "בוגרת", "ומת", "אביה", "נערה", "בוגרת", "ומת", "אביה", "נערה", "שלא", "בגרה", "ומת", "אביה", "נערה", "שמת", "אביה", "ומשמת", "אביה", "בגרה", "בוגרת", "ואביה", "קיים", "נערה", "בוגרת", "ואביה", "קיים", "ר'", "יהודה", "אומר", "אף", "המשיא", "בתו", "הקטנה", "ונתאלמנה", "או", "נתגרשה", "וחזרה", "אצלו", "עדיין", "היא", "נערה"]
def tied (byDays event : Bool) := byDays || event
def joint (accompanies handedOver : Bool) := accompanies && !handedOver
def priorVow (adult orphan transferred : Bool) := adult || orphan || transferred
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context89ap4.drop 7).take 1 = ["אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context89ap4.drop 11).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context89bp1.drop 30).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["שלמו", "יומי", "ולא", "נתגרשה"] ∧
     (words.drop 15).take 5 = ["הלך", "האב", "עם", "שלוחי", "הבעל"] ∧
     (words.drop 29).take 4 = ["דאביה", "ובעלה", "מפירין", "נדריה"] ∧
     (words.drop 40).take 4 = ["מסר", "האב", "לשלוחי", "הבעל"] ∧
     (words.drop 50).take 4 = ["שאין", "הבעל", "מיפר", "בקודמין"]) ∧
    (tied true false = true ∧ tied false false = false ∧ joint true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 55).take 4 = ["תשע", "נערות", "נדריהן", "קיימין"] ∧
     (words.drop 59).take 3 = ["בוגרת", "והיא", "יתומה"]) ∧
    (((context89bp1.drop 40).take 5 = ["וחזרה", "אצלו", "עדיין", "היא", "נערה"]) ∧ (priorVow a o true ≠ priorVow a o false ↔ a = false ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

end Talmud.TakingEffectAndTheHandover
