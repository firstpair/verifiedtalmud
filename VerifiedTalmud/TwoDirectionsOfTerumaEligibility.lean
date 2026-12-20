import VerifiedTalmud.Catalog
/-! 68a:3, 68a:8, 68a:12, 68a:13. For the initial assumption of a pending bond, model loss of prior eligibility and no new entitlement. Changing the age category alone explains neither effect, prompting Abaye’s alternative and Rava’s question. For the listed categories consider a prohibited union. Compare applying that condition alone with requiring disqualification in the next generation as well. Within the marriage case in the objection to Rav Yehuda’s report from Rav, take the text to make return necessary. Independent eligibility conditions can still fail. Distinguish an implication of a positive condition from a negative formulation. Reserve one occurrence for the ordinary outsider. A second can then be assigned the additional function. -/
namespace Talmud.TwoDirectionsOfTerumaEligibility
open Catalog

def paragraph3 : List String := ["ובן", "תשע", "שנים", "וכו':", "קס\"ד", "בשומרת", "יבם", "לבן", "תשע", "ויום", "אחד", "למאי", "אי", "למיפסל", "קטן", "נמי", "מיפסל", "פסיל", "אי", "לאכולי", "גדול", "נמי", "לא", "מאכיל"]
def paragraph8 : List String := ["גופא", "בן", "ט'", "שנים", "ויום", "א'", "גר", "עמוני", "ומואבי", "מצרי", "ואדומי", "כותי", "נתין", "חלל", "וממזר", "שבאו", "על", "כהנת", "לויה", "וישראלית", "פסלן"]
def paragraph12 : List String := ["ההיא", "(ויקרא", "כב,", "יג)", "מושבה", "אל", "בית", "אביה", "כנעוריה", "מלחם", "אביה", "תאכל", "נפקא", "מדקאמר", "רחמנא", "ושבה", "אל", "בית", "אביה", "תאכל", "מכלל", "דמעיקרא", "לא", "אכלה"]
def paragraph13 : List String := ["אי", "מההיא", "הוה", "אמינא", "לאו", "הבא", "מכלל", "עשה", "עשה", "כתב", "רחמנא", "האי", "ללאו", "[לאו]", "(ויקרא", "כב,", "י)", "מוכל", "זר", "לא", "יאכל", "קדש", "נפקא"]
def context68ap4 : List String := ["אמר", "אביי", "הכא", "ביבם", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "עסקינן", "דמדאורייתא", "קניא", "ליה", "סד\"א", "הואיל", "ומדאורייתא", "קניא", "ליה", "וביאתו", "ביאה", "אימא", "לוכיל", "קמ\"ל", "עשו", "ביאת", "בן", "ט'", "שנים", "ויום", "אחד", "כמאמר", "בגדול"]
def context68ap5 : List String := ["א\"ל", "רבא", "אי", "הכי", "סיפא", "דקתני", "ספק", "בן", "ט'", "שנים", "ויום", "אחד", "ספק", "שאינו", "השתא", "ודאי", "בן", "ט'", "לא", "מאכיל", "ספק", "מיבעיא"]
def context68ap9 : List String := ["רבי", "יוסי", "אומר", "כל", "שזרעו", "פסול", "פוסל", "כל", "שאין", "זרעו", "פסול", "אינו", "פוסל", "רשב\"ג", "אומר", "כל", "שאתה", "נושא", "בתו", "אתה", "נושא", "אלמנתו", "וכל", "שאין", "אתה", "נושא", "בתו", "אי", "אתה", "נושא", "אלמנתו:"]
def context68ap10 : List String := ["מנא", "הני", "מילי", "אמר", "רב", "יהודה", "אמר", "רב", "אמר", "קרא", "(ויקרא", "כב,", "יב)", "ובת", "כהן", "כי", "תהיה", "לאיש", "זר", "כיון", "שנבעלה", "לפסול", "לה", "פסלה"]
def context68bp1 : List String := ["ההוא", "מיבעי", "ליה", "לגופיה", "תרי", "וכל", "זר", "כתיבי"]
def words : List String := paragraph3 ++ paragraph8 ++ paragraph12 ++ paragraph13

def pending (wasEligible : Bool) := (wasEligible, false)
def exclusion (prohibited invalidChild checkChild : Bool) :=
  prohibited && (!checkChild || invalidChild)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context68ap4.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context68ap5.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context68ap9.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context68ap10.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context68ap10.drop 6).take 4 = ["אמר", "רב", "אמר", "קרא"]) else
  false

theorem initialReading (prior : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["למאי", "אי", "למיפסל", "קטן", "נמי", "מיפסל", "פסיל"]) ∧
    (pending prior = (true,false) ↔ prior = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

theorem sourceOfDifference (p child : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 6 = ["שבאו", "על", "כהנת", "לויה", "וישראלית", "פסלן"]) ∧
    (exclusion p child false ≠ exclusion p child true ↔ p = true ∧ child = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases child <;> decide

theorem beforeReturn (back eligible : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 65).take 4 = ["מכלל", "דמעיקרא", "לא", "אכלה"]) ∧
    ((back && eligible) ≠ eligible ↔ back = false ∧ eligible = true) := by
  refine ⟨by decide, ?_⟩
  cases back <;> cases eligible <;> decide

theorem twoOccurrences (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context68bp1.drop 4).take 4 = ["תרי", "וכל", "זר", "כתיבי"] ∧
     (words.drop 73).take 5 = ["לאו", "הבא", "מכלל", "עשה", "עשה"]) ∧
    (1 ≤ n → (0 < n-1 ↔ 2 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoDirectionsOfTerumaEligibility
