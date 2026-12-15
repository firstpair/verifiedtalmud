import VerifiedTalmud.Catalog
/-! 21a:5–7. The first flag marks Rava’s practice, the second that word came that Yom Kippur in the Land of Israel was the next day. Rava regularly fasted two days; once his doubt proved correct. The flags are as above. Rav Naḥman (ר״נ) had fasted one day; a man from Damihareya told him the great day was tomorrow in the West, so he fasted a second. -/
namespace Talmud.TwoDaysOfTheFast
open Catalog

def paragraph5 : List String := ["רבא", "הוה", "רגיל", "דהוה", "יתיב", "בתעניתא", "תרי", "יומי", "זימנא", "חדא", "אשתכח", "כוותיה"]
def paragraph6 : List String := ["ר\"נ", "יתיב", "בתעניתא", "כוליה", "יומי", "דכיפורי", "לאורתא", "אתא", "ההוא", "גברא", "א\"ל", "למחר", "יומא", "רבה", "במערבא"]
def paragraph7 : List String := ["א\"ל", "מהיכא", "את", "א\"ל", "מדמהריא", "א\"ל", "דם", "תהא", "אחריתו", "קרי", "עליה", "(איכה", "ד,", "יט)", "קלים", "היו", "רודפינו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev daysFasted (followsRava heardFromTheWest : Bool) : Nat := if followsRava || heardFromTheWest then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "הוה", "רגיל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 2 = ["ר\"נ", "יתיב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 8 = ["רבא", "הוה", "רגיל", "דהוה", "יתיב", "בתעניתא", "תרי", "יומי"]) ∧
    (daysFasted true h = 2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 5 = ["א\"ל", "למחר", "יומא", "רבה", "במערבא"]) ∧
    (daysFasted false true = 2 ∧ daysFasted false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoDaysOfTheFast
