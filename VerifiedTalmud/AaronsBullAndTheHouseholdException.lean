import VerifiedTalmud.Catalog
/-! 13b:11–14. Restrict the alternatives to Aaron’s bull and the internal goat. The flags indicate atonement through each. Apply the preference criterion to the bull and goat respectively. Identify Aaron in the additional proof. -/
namespace Talmud.AaronsBullAndTheHouseholdException
open Catalog

def paragraph11 : List String := ["מאן", "תנא", "להא", "דתנו", "רבנן", "ושחט", "את", "שעיר", "החטאת", "אשר", "לעם", "שאין", "הכהנים", "מתכפרין", "בו", "ובמה", "מתכפרין", "בפרו", "של", "אהרן"]
def paragraph12 : List String := ["יכול", "לא", "יתכפרו", "בפרו", "של", "אהרן", "שהרי", "כבר", "נאמר", "אשר", "לו", "מעתה", "אין", "להן", "כפרה", "כשהוא", "אומר", "יכפר", "על", "הכהנים", "מצינו", "להן", "כפרה"]
def paragraph13 : List String := ["במה", "הן", "מתכפרין", "מוטב", "שיתכפרו", "בפרו", "של", "אהרן", "שהרי", "הותר", "מכללו", "אצל", "ביתו", "ואל", "יתכפרו", "בשעיר", "הנעשה", "בפנים", "שלא", "הותר", "מכללו", "אצל", "ביתו"]
def paragraph14 : List String := ["ואם", "נפשך", "לומר", "הרי", "הוא", "אומר", "(תהלים", "קלה,", "יט)", "בית", "אהרן", "ברכו", "את", "ה'", "בית", "הלוי", "ברכו", "את", "ה'", "יראי", "ה'", "ברכו", "את", "ה'"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev candidate (householdException : Bool) := householdException
abbrev allocation (bull goat : Bool) := (bull || goat) && !goat
abbrev house := «aaron»

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 19).take 1 = ["אהרן"]) else
  false

theorem textualCase (b g : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 11).take 4 = ["שאין", "הכהנים", "מתכפרין", "בו"] ∧
     (words.drop 37).take 6 = ["יכפר", "על", "הכהנים", "מצינו", "להן", "כפרה"]) ∧
    (allocation b g = true ↔ b = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     (words.drop 46).take 10 = ["מוטב", "שיתכפרו", "בפרו", "של", "אהרן", "שהרי", "הותר", "מכללו", "אצל", "ביתו"] ∧
     (words.drop 61).take 5 = ["שלא", "הותר", "מכללו", "אצל", "ביתו"] ∧
     (words.drop 75).take 3 = ["בית", "אהרן", "ברכו"]) ∧
    (house = «aaron» ∧ candidate true ≠ candidate false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AaronsBullAndTheHouseholdException
