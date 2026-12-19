import VerifiedTalmud.Catalog
/-! 103b:13–18. For a confirmed garment of the stated minimum area the model allows either entry of most of it or an olive-bulk. The latter relies on the comparison with a corpse. The house likewise retains its designation during demolition. Under Rav Pappi’s report of Rava, the explicit designations for impurity do not supply a precedent for a condemned sandal in ḥalitza. This formalizes the defense of that report. -/
namespace Talmud.ImpurityDuringDestruction
open Catalog

def paragraph13 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "יד,", "מה)", "ונתץ", "את", "הבית", "אפילו", "בשעת", "נתיצה", "קרוי", "בית"]
def paragraph14 : List String := ["ת\"ש", "מטלית", "שיש", "בו", "שלש", "על", "שלש", "אף", "על", "פי", "שאין", "בו", "כזית", "כיון", "שנכנס", "רובה", "לבית", "טהור", "טמאתהו", "מאי", "לאו", "מוחלטת", "לא", "מוסגרת"]
def paragraph15 : List String := ["אי", "הכי", "אימא", "סיפא", "היו", "בה", "כמה", "זיתים", "כיון", "שנכנס", "ממנה", "כזית", "לבית", "טהור", "טמאתהו"]
def paragraph16 : List String := ["אי", "אמרת", "בשלמא", "מוחלטת", "היינו", "דאיתקש", "למת", "אלא", "אי", "אמרת", "מוסגרת", "אמאי", "איתקש", "למת"]
def paragraph17 : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "יג,", "נב)", "ושרף", "את", "הבגד", "אפילו", "בשעת", "שריפה", "קרוי", "בגד"]
def paragraph18 : List String := ["וליגמר", "מיניה", "איסור", "מטומאה", "לא", "גמרינן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
def context103bp9 : List String := ["אמר", "רב", "פפי", "משמיה", "דרבא", "סנדל", "המוסגר", "לא", "תחלוץ", "בו", "ואם", "חלצה", "חליצתה", "כשרה", "סנדל", "המוחלט", "לא", "תחלוץ", "בו", "ואם", "חלצה", "חליצתה", "פסולה"]
inductive ObjectKind where
  | house | garment | sandal
  deriving DecidableEq
def keepsDesignation (k : ObjectKind) (doomed : Bool) :=
  !doomed || decide (k ≠ .sandal)
def enters (majority oliveBulk : Bool) := majority || oliveBulk
def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((context103bp9.drop 0).take 3 = ["אמר", "רב", "פפי"]) else
  if p = «rava» then decide ((context103bp9.drop 3).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (majority bulk : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["אפילו", "בשעת", "נתיצה", "קרוי", "בית"] ∧
     (words.drop 28).take 6 = ["כיון", "שנכנס", "רובה", "לבית", "טהור", "טמאתהו"] ∧
     (words.drop 47).take 4 = ["כיון", "שנכנס", "ממנה", "כזית"] ∧
     (words.drop 57).take 4 = ["מוחלטת", "היינו", "דאיתקש", "למת"]) ∧
    (keepsDesignation .house true = true ∧ (enters majority bulk = false ↔ majority = false ∧ bulk = false)) := by
  refine ⟨by decide, ?_⟩
  cases majority <;> cases bulk <;> decide

theorem consequence (k : ObjectKind) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 78).take 5 = ["אפילו", "בשעת", "שריפה", "קרוי", "בגד"] ∧
     (words.drop 85).take 4 = ["איסור", "מטומאה", "לא", "גמרינן"]) ∧
    (keepsDesignation k true = false ↔ k = .sandal) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ImpurityDuringDestruction
