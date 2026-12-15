import VerifiedTalmud.Catalog
/-! 6a:1. The dilemma sets two possible rulings against each other, the second being that of Rabbi Shimon (bar Yoḥai, the Tanna). Rabbi Shimon holds that one who wounds destructively on Shabbat is liable when he acts intentionally. The first flag marks his ruling, the second intention. -/
namespace Talmud.DestructiveWoundAsRabbiShimon
open Catalog

def words : List String := ["או", "הלכה", "כר\"ש"]

abbrev options : Nat := 2
abbrev liableOnShabbat (shimonRule intentional : Bool) : Bool := shimonRule && intentional

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["כר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["או", "הלכה"]) ∧
    (options = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 1 = ["הלכה"]) ∧
    (liableOnShabbat true true = true ∧ liableOnShabbat false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DestructiveWoundAsRabbiShimon
