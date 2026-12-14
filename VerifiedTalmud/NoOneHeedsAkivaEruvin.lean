import VerifiedTalmud.Catalog
/-! 61b:9. A true flag marks the rule of Rabbi Akiva about eruv limits. The remark is addressed to a disputant and concerns this rule only. -/
namespace Talmud.NoOneHeedsAkivaEruvin
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "פלגאה", "בעירובין", "לית", "דחש", "להא", "דרבי", "עקיבא:"]

abbrev heeded (akivaRule : Bool) := !akivaRule

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["עקיבא:"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 6 = ["בעירובין", "לית", "דחש", "להא", "דרבי", "עקיבא:"]) ∧
    (heeded a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["אמר", "ליה", "רבא", "פלגאה"]) ∧
    (heeded a ≠ heeded b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoOneHeedsAkivaEruvin
