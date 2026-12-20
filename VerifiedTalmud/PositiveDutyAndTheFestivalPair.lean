import VerifiedTalmud.Catalog
/-! 32b:25. Model only the passage’s obstruction to a proposed override by a positive duty. The pair of an affirmative duty and a prohibition suffices to prevent it. Absence of that pair supplies no general permission. For a shofar otherwise requiring a cut, compare doing without a remedy with the mishna’s permitted use of water or wine when sufficient. Do not assume every defect is curable. -/
namespace Talmud.PositiveDutyAndTheFestivalPair
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "שופר", "עשה", "הוא", "ויו\"ט", "עשה", "ולא", "תעשה", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה:"]
def context32bp23 : List String := ["מתני׳", "שופר", "של", "ר\"ה", "אין", "מעבירין", "עליו", "את", "התחום", "ואין", "מפקחין", "עליו", "את", "הגל", "לא", "עולין", "באילן", "ולא", "רוכבין", "ע\"ג", "בהמה", "ולא", "שטין", "על", "פני", "המים", "ואין", "חותכין", "אותו", "בין", "בדבר", "שהוא", "משום", "שבות", "ובין", "בדבר", "שהוא", "משום", "לא", "תעשה", "אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן"]


def blocked (positive negative : Bool) := positive && negative
def available (needsCut liquidEnough : Bool) := !needsCut || liquidEnough

theorem pairedDuties (n : Bool) :
    ((context32bp23.drop 26).take 14 = ["ואין", "חותכין", "אותו", "בין", "בדבר", "שהוא", "משום", "שבות", "ובין", "בדבר", "שהוא", "משום", "לא", "תעשה"] ∧
     (words.drop 2).take 7 = ["שופר", "עשה", "הוא", "ויו\"ט", "עשה", "ולא", "תעשה"]) ∧
    (blocked true n ≠ blocked false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem withoutCutting (c l : Bool) :
    ((context32bp23.drop 40).take 9 = ["אבל", "אם", "רצה", "ליתן", "לתוכו", "מים", "או", "יין", "יתן"] ∧
     (words.drop 9).take 7 = ["ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה:"]) ∧
    (available c l ≠ available c false ↔ c = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.PositiveDutyAndTheFestivalPair
