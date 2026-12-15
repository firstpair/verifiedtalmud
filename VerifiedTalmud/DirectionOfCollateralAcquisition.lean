import VerifiedTalmud.Catalog
/-! 31b:2–3. Use the lender first. Restrict the comparison to the three pairings in this passage. With a gentile lender and Jewish borrower both accounts deny acquisition of the pledged leaven. -/
namespace Talmud.DirectionOfCollateralAcquisition
open Catalog

def paragraph2 : List String := ["ת\"ק", "סבר", "הני", "מילי", "ישראל", "מישראל", "הוא", "דקרינא", "ביה", "ולך", "תהיה", "צדקה", "אבל", "ישראל", "מנכרי", "לא", "קני"]
def paragraph3 : List String := ["ור\"מ", "סבר", "קל", "וחומר", "ישראל", "מישראל", "קני", "ישראל", "מנכרי", "לא", "כל", "שכן", "אבל", "נכרי", "שהלוה", "את", "ישראל", "על", "חמצו", "אחר", "הפסח", "דברי", "הכל", "עובר", "התם", "ודאי", "נכרי", "מישראל", "לא", "קני"]

def words : List String := paragraph2 ++ paragraph3
abbrev acquires (meir jewishLender jewishBorrower : Bool) := jewishLender && (jewishBorrower || meir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["ור\"מ"]) else
  false

theorem textualCase (l b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 8 = ["ישראל", "מישראל", "הוא", "דקרינא", "ביה", "ולך", "תהיה", "צדקה"] ∧
     (words.drop 12).take 5 = ["אבל", "ישראל", "מנכרי", "לא", "קני"] ∧
     (words.drop 17).take 12 = ["ור\"מ", "סבר", "קל", "וחומר", "ישראל", "מישראל", "קני", "ישראל", "מנכרי", "לא", "כל", "שכן"]) ∧
    ((l || b) = true → (acquires false l b ≠ acquires true l b ↔ l = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 7 = ["אבל", "נכרי", "שהלוה", "את", "ישראל", "על", "חמצו"] ∧
     (words.drop 41).take 6 = ["התם", "ודאי", "נכרי", "מישראל", "לא", "קני"]) ∧
    (acquires m false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DirectionOfCollateralAcquisition
