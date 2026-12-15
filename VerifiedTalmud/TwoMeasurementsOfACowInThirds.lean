import VerifiedTalmud.Catalog
/-! 19a:23. Measure in thirds of a cubit. The two cubits describe only the stated portion of the animal. Assume n animals per team abreast, adding widths without gaps. Leave team size as a parameter. -/
namespace Talmud.TwoMeasurementsOfACowInThirds
open Catalog

def words : List String := ["אחת", "נכנסת", "ואחת", "יוצאת:", "תנא", "רבקה", "נכנסת", "ורבקה", "יוצאת", "ת\"ר", "כמה", "ראשה", "ורובה", "של", "פרה", "שתי", "אמות", "וכמה", "עוביה", "של", "פרה", "אמה", "ושני", "שלישי", "אמה"]

abbrev lengthThirds := 2*3
abbrev widthThirds := 3+2

theorem textualCase  :
    ((words.drop 10).take 7 = ["כמה", "ראשה", "ורובה", "של", "פרה", "שתי", "אמות"] ∧
     (words.drop 17).take 8 = ["וכמה", "עוביה", "של", "פרה", "אמה", "ושני", "שלישי", "אמה"]) ∧
    (lengthThirds = widthThirds + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 5).take 4 = ["רבקה", "נכנסת", "ורבקה", "יוצאת"] ∧
     (words.drop 21).take 4 = ["אמה", "ושני", "שלישי", "אמה"]) ∧
    (n*widthThirds + n*widthThirds = 10*n) := by
  refine ⟨by decide, ?_⟩
  unfold widthThirds; omega

end Talmud.TwoMeasurementsOfACowInThirds
