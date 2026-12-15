import VerifiedTalmud.Catalog
/-! 119a:16–17. It speaks of a stalk, which conveys impurity as a handle. The first flag is that a stalk is present; the second that it serves as a handle. Here too it means the stalk as a handle, and “in their touching” means in their use; without the stalk there is nothing to convey. -/
namespace Talmud.StalkAsAHandle
open Catalog

def paragraph16 : List String := ["כדאמר", "רב", "אחא", "בריה", "דרבא", "בקולחא", "ומשום", "יד"]
def paragraph17 : List String := ["הכא", "נמי", "בקולחא", "ומשום", "יד", "ומאי", "במשמישן", "בתשמישן"]

def words : List String := paragraph16 ++ paragraph17
abbrev conveysImpurity (stalkPresent servesAsHandle : Bool) := stalkPresent && servesAsHandle

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 5).take 3 = ["בקולחא", "ומשום", "יד"]) ∧
    (conveysImpurity true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     (words.drop 13).take 3 = ["ומאי", "במשמישן", "בתשמישן"]) ∧
    (conveysImpurity false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StalkAsAHandle
