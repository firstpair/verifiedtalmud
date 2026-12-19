import VerifiedTalmud.Catalog
/-! 45b:10–13. In the legal argument the repeated verb supplies a local exception when the stated mode is unavailable. Availability removes the need for substitution on either reading. The other specified fallback concerns the court’s appointment in the absence of a blood avenger. Under the answer declining generalization, both exceptions survive without resolving the witnesses clause against Shmuel. -/
namespace Talmud.TwoSpecificSubstitutions
open Catalog

def paragraph10 : List String := ["ומי", "בעינן", "קרא", "כדכתיב", "והתניא", "(במדבר", "לה,", "כא)", "מות", "יומת", "המכה", "רוצח", "הוא", "אין", "לי", "אלא", "במיתה", "הכתובה", "בו", "מנין", "שאם", "אי", "אתה", "יכול", "להמיתו", "במיתה", "הכתובה", "בו", "שאתה", "ממיתו", "בכל", "מיתה", "שאתה", "יכול", "להמיתו", "ת\"ל", "מות", "יומת", "המכה", "מכל", "מקום"]
def paragraph11 : List String := ["שאני", "התם", "דאמר", "קרא", "מות", "יומת"]
def paragraph12 : List String := ["וליגמר", "מיניה", "משום", "דהוה", "רוצח", "וגואל", "הדם", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph13 : List String := ["רוצח", "הא", "דאמרן", "גואל", "הדם", "מאי", "היא", "דתניא", "(במדבר", "לה,", "כא)", "גואל", "הדם", "ימית", "את", "הרוצח", "מצוה", "בגואל", "הדם", "ומניין", "שאם", "אין", "לו", "גואל", "שב\"ד", "מעמידין", "לו", "גואל", "שנאמר", "(במדבר", "לה,", "יט)", "בפגעו", "בו", "מכל", "מקום"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context45bp7 : List String := ["אמר", "שמואל", "נקטעה", "יד", "העדים", "פטור", "מאי", "טעמא", "דבעינא", "(דברים", "יז,", "ז)", "יד", "העדים", "תהיה", "בו", "בראשונה", "וליכא"]
inductive Clause where
  | sentence | avenger | witnesses
  deriving DecidableEq
def alternative (generalize available : Bool) (c : Clause) :=
  !available && (generalize || c != .witnesses)
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context45bp7.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (g a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ומי", "בעינן", "קרא", "כדכתיב"] ∧
     (words.drop 20).take 4 = ["שאם", "אי", "אתה", "יכול"] ∧
     (words.drop 41).take 6 = ["שאני", "התם", "דאמר", "קרא", "מות", "יומת"]) ∧
    (((context45bp7.drop 12).take 6 = ["יד", "העדים", "תהיה", "בו", "בראשונה", "וליכא"]) ∧ (alternative g a .sentence = true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

theorem consequence (a : Bool) (c : Clause) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 51).take 7 = ["רוצח", "וגואל", "הדם", "שני", "כתובין", "הבאין", "כאחד"] ∧
     (words.drop 63).take 2 = ["אין", "מלמדין"] ∧
     (words.drop 85).take 8 = ["שאם", "אין", "לו", "גואל", "שב\"ד", "מעמידין", "לו", "גואל"]) ∧
    (((context45bp7.drop 12).take 6 = ["יד", "העדים", "תהיה", "בו", "בראשונה", "וליכא"]) ∧ (alternative true a c ≠ alternative false a c ↔ a = false ∧ c = .witnesses)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.TwoSpecificSubstitutions
