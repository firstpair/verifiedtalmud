import VerifiedTalmud.Catalog
/-! 44b:10–11. Distinguish the minimum for atonement on the external altar from completion of a prescribed number. Subtract omitted placements from the total. At least one must remain for this particular sufficiency test. -/
namespace Talmud.OnePlacementAndThePrescribedTotal
open Catalog

def paragraph10 : List String := ["המתנות", "שעל", "מזבח", "החיצון", "אין", "מעכבות", "זו", "את", "זו:"]
def paragraph11 : List String := ["ת\"ר", "מנין", "לכל", "הניתנין", "על", "מזבח", "החיצון", "שנתנן", "במתנה", "אחת", "שכיפר", "שנאמר", "(דברים", "יב,", "כז)", "ודם", "זבחיך", "ישפך", "על", "מזבח", "ה'", "אלהיך:"]

def words : List String := paragraph10 ++ paragraph11
abbrev threshold113 (performed : Nat) := 1 ≤ performed

theorem textualCase (n : Nat) :
    ((words.drop 0).take 9 = ["המתנות", "שעל", "מזבח", "החיצון", "אין", "מעכבות", "זו", "את", "זו:"] ∧
     (words.drop 16).take 4 = ["שנתנן", "במתנה", "אחת", "שכיפר"]) ∧
    (threshold113 1 ∧ 1 < n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold threshold113
  omega

theorem consequence (n omitted : Nat) :
    ((words.drop 4).take 5 = ["אין", "מעכבות", "זו", "את", "זו:"] ∧
     (words.drop 17).take 3 = ["במתנה", "אחת", "שכיפר"]) ∧
    (threshold113 (n - omitted) ↔ omitted < n) := by
  refine ⟨by decide, ?_⟩
  unfold threshold113
  omega

end Talmud.OnePlacementAndThePrescribedTotal
