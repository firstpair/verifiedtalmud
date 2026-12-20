import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68b:2. Compare the two requirements in Rava’s discussion. One tests for the presence of ash before burning, the other for a slope. Treat them as separate site features. Keep the same site and geometry. The proposed operation changes the result of just the ash test. -/
namespace Talmud.AshesOrASlopingSite
open Catalog

def words : List String := ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "ר'", "אליעזר", "בן", "יעקב", "הוא", "דתניא", "(ויקרא", "ד,", "יב)", "אל", "שפך", "הדשן", "ישרף", "שיהא", "לשם", "דשן", "רבי", "אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]


def passes (slopeRule ashes slope : Bool) := if slopeRule then slope else ashes
def close := words.drop 29
def opening := words.take 8

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «eliezer-ben-yaakov-yoma-68b» then decide ((words.drop 24).take 5 = ["רבי", "אליעזר", "בן", "יעקב", "אומר"]) else
  false

theorem twoReadings (a s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «eliezer-ben-yaakov-yoma-68b» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי"] ∧
     (words.drop 21).take 11 = ["שיהא", "לשם", "דשן", "רבי", "אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]) ∧
    (passes true a s ≠ passes false a s ↔ a ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem changingTheSite (r s : Bool) :
    (inPassage «eliezer-ben-yaakov-yoma-68b» = true ∧
     (words.drop 21).take 3 = ["שיהא", "לשם", "דשן"] ∧
     (words.drop 29).take 3 = ["שיהא", "מקומו", "משופך"]) ∧
    ((passes r true s ≠ passes r false s) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.AshesOrASlopingSite
