import VerifiedTalmud.Catalog
/-! 74a:5. A true flag marks a person who is not a Levite. Classify by Levite status alone. -/
namespace Talmud.FirstTitheNonLevites
open Catalog

def words : List String := ["אלא", "מעשר", "ראשון", "ור'", "מאיר", "היא", "דאמר", "מעשר", "ראשון", "אסור", "לזרים"]

abbrev permitted (nonLevite : Bool) := !nonLevite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 1 = ["מאיר"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 4 = ["מעשר", "ראשון", "אסור", "לזרים"]) ∧
    (permitted z = false ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["אלא", "מעשר", "ראשון"]) ∧
    (permitted a = permitted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FirstTitheNonLevites
