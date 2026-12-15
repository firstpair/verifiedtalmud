import VerifiedTalmud.Catalog
/-! 55b:14. Rav Huna says those who dwell in huts are measured only from the doors of their houses, not from the edge of a city; the inputs are the door and the city edge positions. Rav Huna; anyone the model marks as giving this ruling is he. -/
namespace Talmud.RavHunaOnHutDwellers
open Catalog

def words : List String := ["אמר", "רב", "הונא", "יושבי", "צריפין", "אין", "מודדין", "להן", "אלא", "מפתח", "בתיהן"]

abbrev measureFrom (hutDweller : Bool) (door cityEdge : Nat) : Nat := if hutDweller then door else cityEdge
abbrev ruled (p : Person) : Bool := decide (p = «rav-huna»)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 2 = ["מפתח", "בתיהן"]) ∧
    (∀ d c : Nat, measureFrom true d c = d ∧ measureFrom false d c = c) := by
  refine ⟨by decide, ?_⟩
  intro d c
  simp [measureFrom]

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "הונא"]) ∧
    (∀ p : Person, ruled p = true → p = «rav-huna») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavHunaOnHutDwellers
