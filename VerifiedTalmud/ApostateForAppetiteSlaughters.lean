import VerifiedTalmud.Catalog
/-! 3a:13. The first flag records that the transgressor eats carcasses only to satisfy his appetite, not to spite; the second that a knife is checked and given to him, as the passage goes on to say. Rav Ashi follows Rava, who calls a transgressor for appetite one who eats carcasses when permitted food is not at hand. -/
namespace Talmud.ApostateForAppetiteSlaughters
open Catalog

def words : List String := ["רב", "אשי", "אמר", "הכי", "קתני", "הכל", "שוחטין", "ואפילו", "ישראל", "מומר", "מומר", "למאי", "לאכול", "נבילות", "לתיאבון", "וכדרבא", "דאמר", "רבא", "ישראל", "מומר", "אוכל", "נבילות", "לתיאבון"]

abbrev slaughterValid (forAppetite knifeChecked : Bool) := forAppetite && knifeChecked

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 5 = ["הכל", "שוחטין", "ואפילו", "ישראל", "מומר"]) ∧
    (slaughterValid true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["לאכול", "נבילות", "לתיאבון"]) ∧
    (slaughterValid false true = false ∧ slaughterValid true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ApostateForAppetiteSlaughters
