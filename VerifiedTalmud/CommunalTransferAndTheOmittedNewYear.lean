import VerifiedTalmud.Catalog
/-! 7b:1–2. For donated property the transfer must be unreserved. The teaching declines to presume a defect merely because the source was private. Acceptance after the fact of an offering funded from the earlier collection defeats an absolute cutoff. -/
namespace Talmud.CommunalTransferAndTheOmittedNewYear
open Catalog

def paragraph1 : List String := ["לא", "ימסרם", "לצבור", "יפה", "יפה", "קא", "משמע", "לן"]
def paragraph2 : List String := ["ותנא", "דידן", "כיון", "דקתני", "אם", "הביא", "יצא", "לא", "פסיקא", "ליה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev decisive452 (oldAccepted : Bool) := !oldAccepted
abbrev public452 (donated completeTransfer : Bool) := donated && completeTransfer

theorem textualCase (c : Bool) :
    ((words.drop 0).take 8 = ["לא", "ימסרם", "לצבור", "יפה", "יפה", "קא", "משמע", "לן"]) ∧
    (public452 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 10).take 8 = ["כיון", "דקתני", "אם", "הביא", "יצא", "לא", "פסיקא", "ליה:"]) ∧
    (decisive452 true = false ∧ decisive452 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommunalTransferAndTheOmittedNewYear
