import VerifiedTalmud.Catalog
/-! 80a:25. Track the two items enumerated in the cited wording. This is a list of the cited improvements, without deciding the minimum construction required elsewhere. The passage proposes support by analogy. Without that analogy the provision of the listed improvements leaves consent to a separate merger independent. -/
namespace Talmud.CompellingAnAlleyContribution
open Catalog

def words : List String := ["לימא", "מסייע", "ליה", "כופין", "אותו", "לעשות", "לחי", "וקורה", "למבוי"]

abbrev required601 (post beam : Bool) := post && beam

theorem textualCase (p b : Bool) :
    ((words.drop 3).take 6 = ["כופין", "אותו", "לעשות", "לחי", "וקורה", "למבוי"]) ∧
    (required601 p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (consent : Bool) :
    ((words.drop 0).take 3 = ["לימא", "מסייע", "ליה"]) ∧
    ((required601 true true && consent) = consent) := by
  refine ⟨by decide, ?_⟩
  cases consent <;> decide

end Talmud.CompellingAnAlleyContribution
