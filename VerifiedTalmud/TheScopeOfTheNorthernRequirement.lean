import VerifiedTalmud.Catalog
/-! 10a:14–15. Classify examples by the feature invoked, allowing overlap in actual offerings. Northern location and participation in inner sin offerings are the two features. Model only the answer to these objections. The wider argument about sprinkling is left open. -/
namespace Talmud.TheScopeOfTheNorthernRequirement
open Catalog

def paragraph14 : List String := ["ואידך", "פריך", "הכי", "מה", "להנך", "שכן", "טעונות", "צפון", "וישנן", "בחטאות", "הפנימיות"]
def paragraph15 : List String := ["ואידך", "השתא", "מיהא", "בשלמים", "קיימין"]

def words : List String := paragraph14 ++ paragraph15
inductive Setting where | mostSacred | innerSin | peace deriving DecidableEq
abbrev distinction (s : Setting) := s = .mostSacred ∨ s = .innerSin

theorem textualCase  :
    ((words.drop 5).take 6 = ["שכן", "טעונות", "צפון", "וישנן", "בחטאות", "הפנימיות"]) ∧
    (distinction .mostSacred ∧ distinction .innerSin) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Setting) :
    ((words.drop 12).take 4 = ["השתא", "מיהא", "בשלמים", "קיימין"]) ∧
    (¬ distinction s ↔ s = .peace) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheScopeOfTheNorthernRequirement
