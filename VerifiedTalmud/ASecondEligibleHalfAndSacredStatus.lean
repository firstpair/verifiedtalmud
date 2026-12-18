import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:14. Rav Ika opens the preceding firstborn comparison at 77b:12. In two equal groups of size h let m be eligible males and f eligible females. Both can count for sacrificial status. In a population of twice h subtract disjoint exclusions x and y. Bound exclusions by the size of each half. -/
namespace Talmud.ASecondEligibleHalfAndSacredStatus
open Catalog

def words : List String := ["ובמוקדשין", "תקבר:", "מ\"ט", "רובא", "בר", "מיקדש", "הוא:"]

def context77bp12 : List String := ["המבכרת", "שהפילה", "[וכו]:", "מאי", "טעמא", "אמר", "רב", "איקא", "בריה", "דרב", "אמי", "רוב", "בהמות", "יולדות", "דבר", "הקדוש", "בבכורה", "ומיעוט", "בהמות", "דבר", "שאינו", "קדוש", "בבכורה", "ומאי", "ניהו", "נדמה"]
abbrev more2000 (eligible half : Nat) := half < eligible
def inPassage (p : Person) : Bool :=
  if p = «rav-ika-b-rav-ami» then decide ((context77bp12.drop 6).take 5 = ["רב", "איקא", "בריה", "דרב", "אמי"]) else
  false

theorem textualCase (m f h : Nat) :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 0).take 7 = ["ובמוקדשין", "תקבר:", "מ\"ט", "רובא", "בר", "מיקדש", "הוא:"]) ∧
    (m ≤ h → (more2000 (m+f) h ↔ h-m < f)) := by
  refine ⟨by decide, ?_⟩
  unfold more2000
  omega

theorem consequence (x y h : Nat) :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 3).take 4 = ["רובא", "בר", "מיקדש", "הוא:"]) ∧
    (x ≤ h → y ≤ h → (¬ more2000 ((h-x)+(h-y)) h ↔ h ≤ x+y)) := by
  refine ⟨by decide, ?_⟩
  unfold more2000
  omega

end Talmud.ASecondEligibleHalfAndSacredStatus
