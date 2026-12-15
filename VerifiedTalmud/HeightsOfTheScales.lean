import VerifiedTalmud.Catalog
/-! 89a:14–15. It hangs three handbreadths in the air and three above the ground: six handbreadths. The merchant’s beam and cord are twelve handbreadths, the shopkeeper’s six: a difference of six. -/
namespace Talmud.HeightsOfTheScales
open Catalog

def paragraph14 : List String := ["ת\"ר", "נפש", "מאזנים", "תלויה", "באויר", "ג'", "טפחים", "וגבוהה", "מן", "הארץ", "שלשה", "טפחים", "וקנה", "ומתנא", "שלה", "שנים", "עשר", "טפחים", "ושל", "צמרים", "ושל", "זגגין", "תלויה", "באויר", "שני", "טפחים", "וגבוהה", "מן", "הארץ", "שני", "טפחים", "וקנה", "ומתנא", "שלה", "ט'", "טפחים"]
def paragraph15 : List String := ["ושל", "חנווני", "ושל", "בעה\"ב", "תלויה", "באויר", "טפח", "וגבוהה", "מן", "הארץ", "טפח", "וקנה", "ומתנא", "שלה", "ששה", "טפחים", "ושל", "טורטני", "תלויה", "באויר", "שלש", "אצבעות", "וגבוהה", "מן", "הארץ", "שלש", "אצבעות", "וקנה", "ומתנא", "שלה", "איני", "יודע"]

def words : List String := paragraph14 ++ paragraph15
abbrev clearance (air ground : Nat) : Nat := air + ground
abbrev cordGap (big small : Nat) : Nat := big - small

theorem textualCase (a g : Nat) :
    ((words.drop 3).take 9 = ["תלויה", "באויר", "ג'", "טפחים", "וגבוהה", "מן", "הארץ", "שלשה", "טפחים"]) ∧
    (a = 3 → g = 3 → clearance a g = 6) := by
  refine ⟨by decide, ?_⟩
  unfold clearance
  omega

theorem consequence (b s : Nat) :
    ((words.drop 47).take 5 = ["וקנה", "ומתנא", "שלה", "ששה", "טפחים"]) ∧
    (b = 12 → s = 6 → cordGap b s = 6) := by
  refine ⟨by decide, ?_⟩
  unfold cordGap
  omega

end Talmud.HeightsOfTheScales
