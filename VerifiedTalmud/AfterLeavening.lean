import VerifiedTalmud.Catalog
/-! The objection begins on 110b. The first of the two examples on the following side concerns liability for further leavening. -/
namespace Talmud.AfterLeavening
open Catalog

def chain : List String := ["והאמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן"]
def principle : List String := ["הכל", "מודים", "במחמץ", "אחר", "מחמץ", "שהוא", "חייב", "שנאמר", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "(ויקרא", "ב,", "יא)", "לא", "תעשה", "חמץ"]

def report (transmitter teacher : Person) :=
  transmitter = «rabbi-chiyya-b-abba» && teacher = «rabbi-yochanan-b-napacha»
theorem succession :
    report «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» = true ∧
    (chain.drop 2).take 3 = ["חייא","בר","אבא"] ∧
    chain.drop 5 = ["אמר","ר'","יוחנן"] ∧
    principle.take 7 = ["הכל","מודים","במחמץ","אחר","מחמץ","שהוא","חייב"] := by decide
theorem citations :
    report «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha» = true ∧
    (principle.drop 11).take 3 = ["לא","תאפה","חמץ"] ∧
    principle.drop 17 = ["לא","תעשה","חמץ"] ∧
    principle[12]? ≠ principle[18]? ∧ principle[13]? = principle[19]? := by decide

end Talmud.AfterLeavening
