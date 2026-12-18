import VerifiedTalmud.Catalog
/-! 24b:11. Ages in years; animals under three answer each one. They too were under three. -/
namespace Talmud.CowsUnderThreeYears
open Catalog

def words : List String := ["איתיביה", "כל", "הני", "תיובתא", "שני", "להו", "פחותה", "מבת", "ג'", "שנים", "ת\"ש", "ואת", "הפרות", "העלו", "עולה", "לה'", "בפחותה", "מבת", "שלש", "שנים"]

abbrev answered2484 (age : Nat) : Bool := age < 3

theorem textualCase  :
    ((words.drop 4).take 6 = ["שני", "להו", "פחותה", "מבת", "ג'", "שנים"]) ∧
    (answered2484 2 = true ∧ answered2484 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ואת", "הפרות", "העלו", "עולה", "לה'"]) ∧
    (answered2484 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowsUnderThreeYears
