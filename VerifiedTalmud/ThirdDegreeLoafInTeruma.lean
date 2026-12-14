import VerifiedTalmud.Catalog
/-! 29a:15–16. A loaf of second degree is disqualified for ordinary food; touching teruma it makes it third degree. The first flag records that the lenient case, one who immersed that day, is stricter regarding teruma; the second that it can be refuted, since he was once a primary source of impurity. -/
namespace Talmud.ThirdDegreeLoafInTeruma
open Catalog

def paragraph15 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מן", "התורה", "אין", "לו", "מדין", "קל", "וחומר", "יש", "לו", "ומה", "טבול", "יום", "שמותר", "בחולין", "פוסל", "בתרומה", "ככר", "שני", "שפסול", "בחולין", "אינו", "דין", "שיעשה", "שלישי", "בתרומה"]
def paragraph16 : List String := ["איכא", "למיפרך", "מה", "לטבול", "יום", "שכן", "אב", "הטומאה"]

def words : List String := paragraph15 ++ paragraph16
def nextDegree (d : Nat) : Nat := d + 1
abbrev inferenceStands (lenientCaseStricter refuted : Bool) := lenientCaseStricter && !refuted

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 27).take 3 = ["שיעשה", "שלישי", "בתרומה"]) ∧
    (d = 2 → nextDegree d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold nextDegree
  omega

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 3 = ["שכן", "אב", "הטומאה"]) ∧
    (inferenceStands true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThirdDegreeLoafInTeruma
