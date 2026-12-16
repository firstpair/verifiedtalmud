import VerifiedTalmud.Catalog
/-! 53b:5. The proposed reconciliation attributes both statements to Rabbi Natan. The first case concerns a forewarned ox and the second an ordinary one. Swapping the assigned statuses still gives a contrast but reverses the textual order. Exactly one orientation matches when the flags differ. -/
namespace Talmud.OneAuthorityWithTwoOxStatuses
open Catalog

def words : List String := ["איבעית", "אימא", "הא", "והא", "כרבי", "נתן", "הא", "במועד", "והא", "בתם"]

abbrev assignment112 (firstWarned secondWarned : Bool) := firstWarned && !secondWarned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 4).take 2 = ["כרבי", "נתן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 4 = ["הא", "והא", "כרבי", "נתן"] ∧
     (words.drop 6).take 4 = ["הא", "במועד", "והא", "בתם"]) ∧
    (assignment112 a b = true → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 6).take 4 = ["הא", "במועד", "והא", "בתם"]) ∧
    (a ≠ b ↔ assignment112 a b ≠ assignment112 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OneAuthorityWithTwoOxStatuses
