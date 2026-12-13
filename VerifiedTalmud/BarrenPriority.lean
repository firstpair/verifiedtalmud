import VerifiedTalmud.Neighbors
import VerifiedTalmud.Catalog

namespace Talmud.BarrenPriority
open Catalog Neighbors

/- SOURCE: Bava Batra 24b:2–13.
MODELING: Compare Abba Shaul’s extension for an otherwise ordinary barren tree with the anonymous city result. Evaluate the value of learning priority while holding the distance fixed. Use the existing remedy table. -/

def selected (p : Person) (r : Rule) := r.speaker = some p

theorem evidence (r : Rule) (h : selected «abba-shaul» r) (d : Nat) :
    (outcome r d .unknown ≠ outcome r d .treeFirst) ↔ d < 50 := by
  have ne : «rabbi-yose-b-chalafta» ≠ «abba-shaul» := by decide
  cases r <;> simp [selected,Rule.speaker,ne] at h
  simp [outcome,cityRemedy]
  <;> split <;> simp_all

theorem asymmetric (r : Rule) (h : selected «abba-shaul» r) (d : Nat) :
    outcome r d .unknown = outcome r d .siteFirst := by
  have ne : «rabbi-yose-b-chalafta» ≠ «abba-shaul» := by decide
  cases r <;> simp [selected,Rule.speaker,ne] at h
  simp [outcome,cityRemedy]

theorem extraRange (r : Rule) (h : selected «abba-shaul» r) (d : Nat) :
    (outcome r d .unknown ≠ outcome r d .treeFirst ∧
      outcome (.city .otherBarren) d .unknown = outcome (.city .otherBarren) d .treeFirst)
      ↔ 25 ≤ d ∧ d < 50 := by
  rw [evidence r h]
  simp [outcome,Tree.minimum,cityRemedy]
  <;> split <;> simp_all <;> omega

end Talmud.BarrenPriority
