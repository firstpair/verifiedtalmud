import VerifiedTalmud.Catalog
/-! 39a:16–17. Use one for the first husband’s estate and two for the levir. Availability means the contract can be collected from the first source. Zero denotes an unassigned obligation. The stated deterrent concerns easy divorce. Assignment makes no prediction of actual collection. -/
namespace Talmud.FallbackLiabilityForTheMarriageContract
open Catalog

def paragraph16 : List String := ["ובלבד", "שתהא", "כתובתה", "כו':", "מ\"ט", "אשה", "הקנו", "לו", "מן", "השמים"]
def paragraph17 : List String := ["ואי", "לית", "לה", "מן", "הראשון", "תקינו", "לה", "משני", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה:"]

def words : List String := paragraph16 ++ paragraph17
abbrev liable68 (firstAvailable : Bool) := if firstAvailable then 1 else 2

theorem textualCase (a : Bool) :
    ((words.drop 0).take 3 = ["ובלבד", "שתהא", "כתובתה"] ∧
     (words.drop 10).take 8 = ["ואי", "לית", "לה", "מן", "הראשון", "תקינו", "לה", "משני"]) ∧
    ((liable68 a = 2 ↔ a = false) ∧ (liable68 a = 1 ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 9 = ["תקינו", "לה", "משני", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה:"]) ∧
    (liable68 a ≠ 0 ∧ (liable68 a = 1 ∨ liable68 a = 2)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FallbackLiabilityForTheMarriageContract
