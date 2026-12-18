import VerifiedTalmud.Catalog
/-! 21a:9. In the alternative exposition treat Torah study and a performed mitzva as two separate merits. Test only the extinguishing effect described here. The comparison with love in the Song of Songs protects study. The test presupposes no minimum amount of merit for a delay. -/
namespace Talmud.ExtinguishingMeritInTheAlternativeReading
open Catalog

def words : List String := ["ד\"א", "עבירה", "מכבה", "מצוה", "ואין", "עבירה", "מכבה", "תורה", "שנאמר", "(שיר", "השירים", "ח,", "ז)", "מים", "רבים", "לא", "יוכלו", "לכבות", "את", "האהבה"]

abbrev remains1601 (study deed transgression : Bool) := (study, deed && !transgression)

theorem textualCase (s d : Bool) :
    ((words.drop 1).take 7 = ["עבירה", "מכבה", "מצוה", "ואין", "עבירה", "מכבה", "תורה"]) ∧
    (remains1601 s d true ≠ remains1601 s d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 13).take 7 = ["מים", "רבים", "לא", "יוכלו", "לכבות", "את", "האהבה"]) ∧
    (remains1601 s d true = (true,false) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.ExtinguishingMeritInTheAlternativeReading
