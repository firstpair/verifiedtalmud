import VerifiedTalmud.Catalog
/-! 3a:6–7. The flags mark death and illness within twelve months. The objection infers that if he only fell ill it is a bill of divorce; the answer says illness too voids it. The flags mark a husband already dead and a fulfilled condition. A bill of divorce cannot take effect after death. -/
namespace Talmud.DivorceThatFailsAtDeath
open Catalog

def paragraph6 : List String := ["מיתיבי", "הרי", "זה", "גיטיך", "אם", "לא", "באתי", "מכאן", "ועד", "שנים", "עשר", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "אינו", "גט", "מת", "הוא", "דאינו", "גט", "הא", "חלה", "הרי", "זה", "גט"]
def paragraph7 : List String := ["לעולם", "אימא", "לך", "חלה", "נמי", "אינו", "גט", "והיא", "גופה", "קמ\"ל", "דאין", "גט", "לאחר", "מיתה"]

def words : List String := paragraph6 ++ paragraph7
abbrev validGet (died ill : Bool) := !died && !ill
abbrev afterDeath (dead conditionMet : Bool) := !dead && conditionMet

theorem textualCase (i d : Bool) :
    ((words.drop 19).take 9 = ["מת", "הוא", "דאינו", "גט", "הא", "חלה", "הרי", "זה", "גט"]) ∧
    (validGet true i = false ∧ validGet d true = false ∧ validGet false false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 38).take 4 = ["דאין", "גט", "לאחר", "מיתה"]) ∧
    (afterDeath true c = false ∧ afterDeath false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DivorceThatFailsAtDeath
