import VerifiedTalmud.Catalog
/-! 79b:4–5. In Rava’s reading of the school of Ḥizkiyya the comparison already covers sheer inadvertence. Remove that overlap from lack of intent toward this particular victim. Assume a capital judgment independently precludes monetary liability for this single act. Given the explicit exemption, a distinct application requires a case outside capital liability. -/
namespace Talmud.MisdirectedIntentAndTheExtraExemption
open Catalog

def paragraph4 : List String := ["מאי", "שאין", "מתכוין", "אילימא", "שאין", "מתכוין", "כלל", "היינו", "שוגג", "אלא", "פשיטא", "שאין", "מתכוין", "לזה", "אלא", "לזה", "וקתני", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון", "ואי", "בר", "קטלא", "הוא", "מאי", "איצטריך", "למיפטריה", "ממון"]
def paragraph5 : List String := ["אלא", "לאו", "שמע", "מינה", "לאו", "בר", "קטלא", "הוא", "ולאו", "בר", "ממונא", "הוא:"]

def words : List String := paragraph4 ++ paragraph5
def context79bp2 : List String := ["אמר", "רבא", "האי", "דתנא", "דבי", "חזקיה", "מפקא", "מדרבי", "ומפקא", "מדרבנן", "דתנא", "דבי", "חזקיה", "(ויקרא", "כד,", "כא)", "מכה", "אדם", "ומכה", "בהמה"]
def context79bp3 : List String := ["מה", "מכה", "בהמה", "לא", "חלקת", "בה", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאינו", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לפוטרו", "ממון", "אלא", "לחייבו", "ממון", "אף", "מכה", "אדם", "לא", "תחלוק", "בו", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]
inductive Intent where
  | none | other | actual
  deriving DecidableEq
def inadvertent (i : Intent) := i == .none
def aimedHere (i : Intent) := i == .actual
def newCase (capital money : Bool) := !capital && !money
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context79bp2.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «hizkiyah-b-hiyya» then decide ((context79bp2.drop 4).take 2 = ["דבי", "חזקיה"]) else
  false

theorem textualCase (i : Intent) :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 3).take 6 = ["אילימא", "שאין", "מתכוין", "כלל", "היינו", "שוגג"] ∧
     (words.drop 11).take 5 = ["שאין", "מתכוין", "לזה", "אלא", "לזה"]) ∧
    (((context79bp3.drop 29).take 7 = ["בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאין", "מתכוין"]) ∧ ((aimedHere i = false ∧ inadvertent i = false) ↔ i = .other)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (capital money : Bool) :
    (inPassage «rava» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 19).take 3 = ["אלא", "לפוטרו", "ממון"] ∧
     (words.drop 22).take 8 = ["ואי", "בר", "קטלא", "הוא", "מאי", "איצטריך", "למיפטריה", "ממון"] ∧
     (words.drop 34).take 8 = ["לאו", "בר", "קטלא", "הוא", "ולאו", "בר", "ממונא", "הוא:"]) ∧
    (((context79bp3.drop 41).take 5 = ["לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]) ∧ ((money = false ∧ (capital = true → money = false) ∧ ¬ (money = false ↔ capital = true)) ↔ newCase capital money = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases capital <;> cases money <;> decide

end Talmud.MisdirectedIntentAndTheExtraExemption
