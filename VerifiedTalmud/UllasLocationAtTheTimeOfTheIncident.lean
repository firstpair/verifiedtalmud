import VerifiedTalmud.Catalog
/-! 22b:1. The speaker is named at the end of 22a. On this journey the party entered the land at the crossing, after the incident. The objection concerns the place of the incident. The two classifications differ precisely when the crossing intervenes. -/
namespace Talmud.UllasLocationAtTheTimeOfTheIncident
open Catalog

def words : List String := ["לא", "עברינן", "ירדנא"]

abbrev beyond749 (crossing event : Nat) := crossing ≤ event

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["לא", "עברינן", "ירדנא"]) else
  false

theorem textualCase (e c : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["לא", "עברינן", "ירדנא"]) ∧
    (e < c → ¬ beyond749 c e) := by
  refine ⟨by decide, ?_⟩
  unfold beyond749
  omega

theorem consequence (e c r : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["לא", "עברינן", "ירדנא"]) ∧
    (e ≤ r → ((¬ beyond749 c e ∧ beyond749 c r) ↔ e < c ∧ c ≤ r)) := by
  refine ⟨by decide, ?_⟩
  unfold beyond749
  omega

end Talmud.UllasLocationAtTheTimeOfTheIncident
