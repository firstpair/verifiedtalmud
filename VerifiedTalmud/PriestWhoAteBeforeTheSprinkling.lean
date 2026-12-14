import VerifiedTalmud.Catalog
/-! 18b:3–4. The first flag marks eating before the sprinkling, the second counting a prohibition inferred from a positive command as a full prohibition, as Rav Giddel’s statement does. The first flag marks counting an inferred prohibition as a full one, the second the explicit verse “this you shall not eat”. The explicit verse is needed only if the inference is a mere positive command. -/
namespace Talmud.PriestWhoAteBeforeTheSprinkling
open Catalog

def paragraph3 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "(סימן", "כוז\"א)", "כהן", "שאכל", "מחטאת", "ואשם", "לפני", "זריקה", "לוקה", "מאי", "טעמא", "דאמר", "קרא", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כופר", "בהם", "לאחר", "כפרה", "אין", "לפני", "כפרה", "לא", "לאו", "הבא", "מכלל", "עשה", "לאו", "הוא"]
def paragraph4 : List String := ["מתיב", "רבא", "(דברים", "יד,", "ו)", "וכל", "בהמה", "מפרסת", "פרסה", "ושוסעת", "שסע", "שתי", "פרסות", "מעלת", "גרה", "בבהמה", "אותה", "תאכלו", "אותה", "תאכלו", "ואין", "בהמה", "אחרת", "תאכלו", "ואי", "כדקאמרת", "(דברים", "יד,", "ז)", "את", "זה", "לא", "תאכלו", "למה", "לי"]

def words : List String := paragraph3 ++ paragraph4
abbrev flogged (beforeSprinkling derivedIsLav : Bool) : Bool := beforeSprinkling && derivedIsLav
abbrev explicitNeeded (derivedIsLav hasExplicit : Bool) : Bool := hasExplicit && !derivedIsLav

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["גידל", "אמר", "רב"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["כהן", "שאכל", "מחטאת", "ואשם", "לפני", "זריקה", "לוקה"]) ∧
    (flogged true true = true ∧ flogged false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 67).take 6 = ["את", "זה", "לא", "תאכלו", "למה", "לי"]) ∧
    (explicitNeeded d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PriestWhoAteBeforeTheSprinkling
