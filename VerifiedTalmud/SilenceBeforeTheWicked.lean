import VerifiedTalmud.Catalog
/-! 7a:5–7. The verse he wrote says to keep a curb on the mouth even while the wicked stands opposite. The first flag marks the power to inform, the second keeping silent. Silence before God together with rising early and staying late at the study hall; then they fall on their own. The paragraph ends with Geneiva placed in a neck iron. -/
namespace Talmud.SilenceBeforeTheWicked
open Catalog

def paragraph5 : List String := ["שלח", "ליה", "מר", "עוקבא", "לר'", "אלעזר", "בני", "אדם", "העומדים", "עלי", "ובידי", "למסרם", "למלכות", "מהו"]
def paragraph6 : List String := ["שרטט", "וכתב", "ליה", "(תהלים", "לט,", "ב)", "אמרתי", "אשמרה", "דרכי", "מחטוא", "בלשוני", "אשמרה", "לפי", "מחסום", "בעוד", "רשע", "לנגדי", "אע\"פ", "שרשע", "לנגדי", "אשמרה", "לפי", "מחסום"]
def paragraph7 : List String := ["שלח", "ליה", "קא", "מצערי", "לי", "טובא", "ולא", "מצינא", "דאיקום", "בהו", "שלח", "ליה", "(תהלים", "לז,", "ז)", "דום", "לה'", "והתחולל", "לו", "דום", "לה'", "והוא", "יפילם", "לך", "חללים", "חללים", "השכם", "והערב", "עליהן", "לבהמ\"ד", "והן", "כלין", "מאיליהן", "הדבר", "יצא", "מפי", "ר\"א", "ונתנוהו", "לגניבא", "בקולר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev informs (ableToInform keepsSilence : Bool) := ableToInform && !keepsSilence
abbrev fallOnTheirOwn (silentBeforeGod earlyAndLateAtStudy : Bool) := silentBeforeGod && earlyAndLateAtStudy

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 2).take 2 = ["מר", "עוקבא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 4 = ["אלעזר", "בני", "אדם", "העומדים"]) else
  if p = «geniva» then decide ((words.drop 75).take 2 = ["לגניבא", "בקולר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «geniva» = true ∧
     (words.drop 28).take 3 = ["בעוד", "רשע", "לנגדי"]) ∧
    (informs a true = false ∧ informs true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «geniva» = true ∧
     (words.drop 58).take 5 = ["והוא", "יפילם", "לך", "חללים", "חללים"]) ∧
    (fallOnTheirOwn true true = true ∧ fallOnTheirOwn false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SilenceBeforeTheWicked
