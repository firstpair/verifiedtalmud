import VerifiedTalmud.Catalog
/-! 101b:6–10. Track the concluding blessing at departure and a new initial blessing on return. Each flag denotes someone who remains behind. Hold fixed food requiring a blessing in its original place. Nahman bar Yitzhak’s reply is only introduced here. -/
namespace Talmud.ContinuityOfTheRecliningGroup
open Catalog

def paragraph6 : List String := ["מיתיבי", "בני", "חבורה", "שהיו", "מסובין", "לשתות", "ועקרו", "רגליהן", "לצאת", "לקראת", "חתן", "או", "לקראת", "כלה", "כשהן", "יוצאין", "אין", "טעונין", "ברכה", "למפרע", "כשהן", "חוזרין", "אין", "טעונין", "ברכה", "לכתחלה"]
def paragraph7 : List String := ["בד\"א", "שהניחו", "שם", "זקן", "או", "חולה", "אבל", "לא", "הניחו", "שם", "לא", "זקן", "ולא", "חולה", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "כשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]
def paragraph8 : List String := ["מדקתני", "עקרו", "רגליהן", "מכלל", "דבדברים", "הטעונין", "ברכה", "לאחריהן", "במקומן", "עסקינן", "וטעמא", "דהניחו", "שם", "זקן", "או", "חולה", "הוא", "דכשהן", "יוצאין", "אין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "אין", "טעונין", "ברכה", "לכתחלה"]
def paragraph9 : List String := ["אבל", "לא", "הניחו", "שם", "זקן", "או", "חולה", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה", "קשיא", "לרב", "חסדא"]
def paragraph10 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev blessings (elder sick : Bool) := (!(elder || sick), !(elder || sick))

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 97).take 2 = ["לרב", "חסדא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 100).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 5 = ["בני", "חבורה", "שהיו", "מסובין", "לשתות"] ∧
     (words.drop 26).take 6 = ["בד\"א", "שהניחו", "שם", "זקן", "או", "חולה"] ∧
     (words.drop 40).take 10 = ["כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "כשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]) ∧
    (blessings e s = (true,true) ↔ e = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 54).take 6 = ["דבדברים", "הטעונין", "ברכה", "לאחריהן", "במקומן", "עסקינן"] ∧
     (words.drop 79).take 7 = ["אבל", "לא", "הניחו", "שם", "זקן", "או", "חולה"] ∧
     (words.drop 96).take 3 = ["קשיא", "לרב", "חסדא"] ∧
     (words.drop 99).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    (blessings e s ≠ (false,false) ↔ (!(e || s)) = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.ContinuityOfTheRecliningGroup
