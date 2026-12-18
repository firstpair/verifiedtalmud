import VerifiedTalmud.Catalog
/-! 56a:1–5. Require an act of designation, excluding automatic firstborn sanctity. Eliminate offerings for sin and types available by vow or donation. Leave the calendar open. The analogy transfers the purchase and gift exclusion to the selected category. For candidates otherwise alike the fixed festival time disqualifies the appearance offering. -/
namespace Talmud.SelectingTitheByTheAnalogyToSons
open Catalog

def paragraph1 : List String := ["מה", "בניך", "אין", "בלקוח", "ובמתנה", "אף", "צאנך", "ובקרך", "אינו", "בלקוח", "ובמתנה"]
def paragraph2 : List String := ["והאי", "בבכור", "כתיב", "א\"ק", "(שמות", "כב,", "כט)", "כן", "תעשה", "אם", "אינו", "ענין", "לבכור", "דלא", "איתיה", "בעשייה", "דברחם", "קדוש", "תנהו", "ענין", "למעשר", "בהמה"]
def paragraph3 : List String := ["ואימא", "תנהו", "ענין", "לחטאת", "ולאשם", "דומיא", "דבנך", "מה", "בנך", "שאינו", "בא", "על", "חטא", "אף", "צאנך", "ושורך", "שאינו", "בא", "על", "חטא"]
def paragraph4 : List String := ["ואימא", "תנהו", "ענין", "לעולה", "ולשלמים", "דומיא", "דבנך", "מה", "בנך", "שאינו", "בא", "בנדר", "ונדבה", "אף", "צאנך", "ושורך", "כו'"]
def paragraph5 : List String := ["ואימא", "תנהו", "ענין", "לעולת", "ראייה", "דומיא", "דבנך", "מה", "בנך", "שאין", "קבוע", "לו", "זמן", "אף", "שורך", "וצאנך", "שאין", "קבוע", "לו", "זמן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev candidate1928 (act sin voluntary season : Bool) := act && !sin && !voluntary && !season

theorem textualCase (a s v : Bool) :
    ((words.drop 27).take 6 = ["דברחם", "קדוש", "תנהו", "ענין", "למעשר", "בהמה"] ∧
     (words.drop 42).take 4 = ["שאינו", "בא", "על", "חטא"] ∧
     (words.drop 62).take 4 = ["שאינו", "בא", "בנדר", "ונדבה"]) ∧
    (candidate1928 a s v false = true ↔ a = true ∧ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases v <;> decide

theorem consequence (a s v : Bool) :
    ((words.drop 0).take 5 = ["מה", "בניך", "אין", "בלקוח", "ובמתנה"] ∧
     (words.drop 77).take 6 = ["מה", "בנך", "שאין", "קבוע", "לו", "זמן"]) ∧
    (candidate1928 a s v false ≠ candidate1928 a s v true ↔ a = true ∧ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases v <;> decide

end Talmud.SelectingTitheByTheAnalogyToSons
