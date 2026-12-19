import VerifiedTalmud.Catalog
/-! 77a:13. For an animal giving birth for the first time the text permits giving the placenta to dogs. In the consecrated case it directs burial. The Mishnah singles out burial at a crossroads and hanging on a tree. Ordinary burial in the model excludes the crossroads. -/
namespace Talmud.PlacentaDisposalLimits
open Catalog

def words : List String := ["המבכרת", "שהפילה", "שליא", "ישליכנה", "לכלבים", "ובמוקדשין", "תקבר", "ואין", "קוברין", "אותה", "בפרשת", "דרכים", "ואין", "תולין", "אותה", "באילן", "מפני", "דרכי", "האמורי:"]

inductive Case where
  | ordinaryToDogs | sacredBurial | crossroads | tree
  deriving DecidableEq
def permitted : Case → Bool
  | .ordinaryToDogs | .sacredBurial => true
  | _ => false

theorem textualCase (x : Case) :
    ((words.drop 0).take 7 = ["המבכרת", "שהפילה", "שליא", "ישליכנה", "לכלבים", "ובמוקדשין", "תקבר"]) ∧
    (permitted x = true ↔ x = .ordinaryToDogs ∨ x = .sacredBurial) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [permitted]

theorem consequence (x : Case) :
    ((words.drop 7).take 9 = ["ואין", "קוברין", "אותה", "בפרשת", "דרכים", "ואין", "תולין", "אותה", "באילן"]) ∧
    (permitted x = false ↔ x = .crossroads ∨ x = .tree) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [permitted]

end Talmud.PlacentaDisposalLimits
