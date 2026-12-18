import VerifiedTalmud.Catalog
/-! 19a:5. Distinguish the earlier pouring of oil from bringing to the priests. At the latter step both readings agree. On the aligned account the prefixed vav carries the priestly restriction back to pouring the oil. Compare only these two steps. -/
namespace Talmud.TheConjunctionBeforeBringing
open Catalog

def words : List String := ["אלא", "ה\"ט", "דר\"ש", "והביאה", "וי\"ו", "מוסיף", "על", "ענין", "ראשון"]

abbrev priest1299 (extendsBack earlier : Bool) := !earlier || extendsBack

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["דר\"ש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 1 = ["והביאה"]) ∧
    (priest1299 e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (prior : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 5 = ["וי\"ו", "מוסיף", "על", "ענין", "ראשון"]) ∧
    (priest1299 true prior ≠ priest1299 false prior ↔ prior = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> decide

end Talmud.TheConjunctionBeforeBringing
