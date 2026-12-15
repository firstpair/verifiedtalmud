import VerifiedTalmud.Catalog
/-! 14a:15–16. The number is the degree of impurity, the flag lighting it in a lamp impure from a corpse. Third-degree oil would become second degree. The flags mark a metal lamp and corpse impurity. He speaks of a metal lamp, whose impurity from a corpse is graver. Rav Yehuda is Rav Yehuda bar Yeḥezkel. -/
namespace Talmud.ThirdDegreeOilInACorpseLamp
open Catalog

def paragraph15 : List String := ["הוסיף", "ר'", "עקיבא", "מימיהן", "של", "כהנים", "לא", "נמנעו", "מלהדליק", "כו':", "מכדי", "שמן", "שנפסל", "בטבול", "יום", "מאי", "הוי", "שלישי", "וכי", "מדליק", "ליה", "בנר", "שנטמא", "בטמא", "מת", "מאי", "הוי", "שני"]
def paragraph16 : List String := ["מאי", "קמ\"ל", "שלישי", "מותר", "לעשותו", "שני", "היינו", "הך", "אמר", "רב", "יהודה", "הכא", "בנר", "של", "מתכת", "עסקינן", "דרחמנא", "אמר"]

def words : List String := paragraph15 ++ paragraph16
abbrev degreeAfter (degree : Nat) (lamp : Bool) : Nat := if lamp then degree - 1 else degree
abbrev metalSpecial (metal corpseImpure : Bool) : Bool := metal && corpseImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 1 = ["עקיבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 38).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 15).take 3 = ["מאי", "הוי", "שלישי"]) ∧
    (degreeAfter 3 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 39).take 5 = ["הכא", "בנר", "של", "מתכת", "עסקינן"]) ∧
    (metalSpecial true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdDegreeOilInACorpseLamp
