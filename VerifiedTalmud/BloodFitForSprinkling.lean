import VerifiedTalmud.Catalog
/-! 93a:14–15. A true flag marks offerings of the most sacred order. Lesser offerings, and all the more teruma, are exempt. The flags record that the blood was received in a vessel and is fit for sprinkling. -/
namespace Talmud.BloodFitForSprinkling
open Catalog

def paragraph14 : List String := ["ורבי", "עקיבא", "אותה", "פרט", "לתרומה", "ור\"ש", "לטעמיה", "דאמר", "קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה", "וכ\"ש", "תרומה:"]
def paragraph15 : List String := ["מתני׳", "ניתז", "מן", "הצואר", "על", "הבגד", "אינו", "טעון", "כיבוס", "מן", "הקרן", "ומן", "היסוד", "אינו", "טעון", "כיבוס", "נשפך", "על", "הרצפה", "ואספו", "אין", "טעון", "כיבוס", "אין", "טעון", "כיבוס", "אלא", "דם", "שנתקבל", "בכלי", "וראוי", "להזאה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsScouring (mostHoly : Bool) := mostHoly
abbrev needsLaundering (received fit : Bool) := received && fit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 6 = ["קדשים", "קלים", "אין", "טעונין", "מריקה", "ושטיפה"]) ∧
    (needsScouring m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 39).take 9 = ["אין", "טעון", "כיבוס", "אלא", "דם", "שנתקבל", "בכלי", "וראוי", "להזאה:"]) ∧
    (needsLaundering r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.BloodFitForSprinkling
