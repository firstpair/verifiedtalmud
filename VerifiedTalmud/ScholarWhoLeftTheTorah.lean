import VerifiedTalmud.Catalog
/-! 9a:5–6. One who fathered a mamzer through a forbidden union; a thief can return what he took. The flags mark a wrong that can be restored and a mamzer born of it. Only one who was straight and turned, a Torah scholar who left the Torah. The flags mark one first straight and one who turned. -/
namespace Talmud.ScholarWhoLeftTheTorah
open Catalog

def paragraph5 : List String := ["ר'", "שמעון", "בן", "מנסייא", "אומר", "איזהו", "מעוות", "שאינו", "יכול", "להתקן", "זה", "הבא", "על", "הערוה", "והוליד", "ממנה", "ממזר", "א\"ת", "בגונב", "וגוזל", "יכול", "הוא", "להחזירו", "ויתקן"]
def paragraph6 : List String := ["ר\"ש", "בן", "יוחי", "אומר", "אין", "קורין", "מעוות", "אלא", "למי", "שהיה", "מתוקן", "בתחילה", "ונתעוות", "ואיזה", "זה", "תלמיד", "חכם", "הפורש", "מן", "התורה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev canRepair (restorable mamzer : Bool) := restorable && !mamzer
abbrev crooked (wasStraight turned : Bool) := wasStraight && turned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 0).take 5 = ["ר'", "שמעון", "בן", "מנסייא", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 4 = ["ר\"ש", "בן", "יוחי", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 7 = ["זה", "הבא", "על", "הערוה", "והוליד", "ממנה", "ממזר"]) ∧
    (canRepair true m = !m ∧ canRepair false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 8 = ["אין", "קורין", "מעוות", "אלא", "למי", "שהיה", "מתוקן", "בתחילה"]) ∧
    (crooked true t = t ∧ crooked false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ScholarWhoLeftTheTorah
