import VerifiedTalmud.Catalog
/-! 91a:9–12. For Mar Zutra’s report of Rav Pappa take one dinar as threshold. The separate rule counting the other marriage contract can supply the surplus even with no independent remainder. The proposed three-wife counterexample has no competing son through the surviving wife. A concern about strife would distinguish the two-wife case with such a son. The express ruling removes that objection. -/
namespace Talmud.TheSurplusAndTheConcernForStrife
open Catalog

def paragraph9 : List String := ["בשלמא", "אי", "אשמעינן", "אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דיכרין", "ולא", "אשמעינן", "כתובה", "נעשית", "מותר", "לחברתה", "הוה", "אמינא", "אי", "איכא", "מותר", "דינר", "אין", "אי", "לא", "לא"]
def paragraph10 : List String := ["אלא", "לישמעינן", "כתובה", "נעשית", "מותר", "לחברתה", "ואנא", "ידענא", "משום", "דאחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין"]
def paragraph11 : List String := ["אי", "אשמעינן", "הכי", "הוה", "אמינא", "כגון", "שנשא", "שלש", "נשים", "ומתו", "שתים", "בחייו", "ואחת", "במותו", "והך", "דמיית", "לאחר", "מיתה", "יולדת", "נקבה", "היא", "ולאו", "בת", "ירושה", "היא"]
def paragraph12 : List String := ["אבל", "אחת", "בחייו", "ואחת", "במותו", "והא", "דלאחר", "מיתה", "יולדת", "זכר", "היא", "אימא", "ליחוש", "לאינצויי", "קמ\"ל:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context91ap8 : List String := ["אמר", "מר", "זוטרא", "משמיה", "דרב", "פפא", "הלכתא", "אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין", "וכתובה", "נעשית", "מותר", "לחברתה"]
def surplus (extra otherContract : Nat) (countContract : Bool) :=
  extra + if countContract then otherContract else 0
def contested (maleHeir excludeDisputes : Bool) :=
  maleHeir && excludeDisputes
def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((context91ap8.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-pappa» then decide ((context91ap8.drop 4).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["אחת", "בחייו", "ואחת", "במותו"] ∧
     (words.drop 20).take 4 = ["אי", "איכא", "מותר", "דינר"] ∧
     (words.drop 30).take 4 = ["כתובה", "נעשית", "מותר", "לחברתה"]) ∧
    (1 ≤ v → surplus 0 v false < 1 ∧ 1 ≤ surplus 0 v true) := by
  refine ⟨by decide, ?_⟩
  simp [surplus]

theorem consequence (h c : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 52).take 3 = ["שנשא", "שלש", "נשים"] ∧
     (words.drop 64).take 3 = ["יולדת", "נקבה", "היא"] ∧
     (words.drop 79).take 3 = ["יולדת", "זכר", "היא"] ∧
     (words.drop 82).take 4 = ["אימא", "ליחוש", "לאינצויי", "קמ\"ל:"]) ∧
    (contested false c = false ∧ contested true c = c ∧ contested h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.TheSurplusAndTheConcernForStrife
