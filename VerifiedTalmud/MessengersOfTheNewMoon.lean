import VerifiedTalmud.Catalog
/-! 18a:15–16. The flag marks a time when the Temple stands. Six months: Nisan, Av, Elul, Tishrei, Kislev and Adar. The same flag. Iyyar was added for the second Pesaḥ. -/
namespace Talmud.MessengersOfTheNewMoon
open Catalog

def paragraph15 : List String := ["מתני׳", "על", "ששה", "חדשים", "השלוחין", "יוצאין", "על", "ניסן", "מפני", "הפסח", "על", "אב", "מפני", "התענית", "על", "אלול", "מפני", "ר\"ה", "על", "תשרי", "מפני", "תקנת", "המועדות", "על", "כסליו", "מפני", "חנוכה", "ועל", "אדר", "מפני", "הפורים"]
def paragraph16 : List String := ["וכשהיה", "בהמ\"ק", "קיים", "יוצאין", "אף", "על", "אייר", "מפני", "פסח", "קטן"]

def words : List String := paragraph15 ++ paragraph16
abbrev months (templeStands : Bool) : Nat := if templeStands then 7 else 6

theorem textualCase (t : Bool) :
    ((words.drop 1).take 5 = ["על", "ששה", "חדשים", "השלוחין", "יוצאין"]) ∧
    (months false = 6 ∧ months t ≥ 6) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 34).take 7 = ["יוצאין", "אף", "על", "אייר", "מפני", "פסח", "קטן"]) ∧
    (months true = 7 ∧ months t ≤ 7) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MessengersOfTheNewMoon
