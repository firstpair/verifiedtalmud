import VerifiedTalmud.Catalog
/-! 12a:9. The verse does not say “if he kills”, a condition; he reads “the avenger shall kill” as a command, so killing is an obligation. The verse does not say “he shall kill”; for him it is neither command nor condition, so the avenger is permitted but not obligated. -/
namespace Talmud.AvengerCommandedOrPermitted
open Catalog

def words : List String := ["מאי", "טעמא", "דרבי", "יוסי", "הגלילי", "מי", "כתיב", "אם", "רצח", "ורבי", "עקיבא", "מי", "כתיב", "ירצח"]

abbrev avengerObligated (verbIsCommand verbIsConditional : Bool) := verbIsCommand && !verbIsConditional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 4 = ["מי", "כתיב", "אם", "רצח"]) ∧
    (avengerObligated true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["ורבי", "עקיבא", "מי", "כתיב", "ירצח"]) ∧
    (avengerObligated false false = false ∧ avengerObligated true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvengerCommandedOrPermitted
