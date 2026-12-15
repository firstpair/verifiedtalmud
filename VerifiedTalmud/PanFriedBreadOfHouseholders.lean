import VerifiedTalmud.Catalog
/-! 37a:11. The baraita lists sponge cakes, honey cakes, spiced cakes, pan-fried bread and bread mixed with teruma: five kinds. The first flag marks bread made by ordinary householders, the second that it is boiled. He explains it as the boiled bread of householders. -/
namespace Talmud.PanFriedBreadOfHouseholders
open Catalog

def words : List String := ["ת\"ר", "הסופגנין", "והדובשנין", "ואיסקריטין", "וחלת", "המסרת", "והמדומע", "פטורים", "מן", "החלה", "מאי", "חלת", "המסרת", "אמר", "רבי", "יהושע", "בן", "לוי", "זה", "חלוט", "של", "בעלי", "בתים"]

abbrev exemptItems : List String := ["sponge cakes", "honey cakes", "spiced cakes", "pan-fried bread", "mixed teruma bread"]
abbrev panBread (householder boiled : Bool) : Bool := householder && boiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 13).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 1).take 3 = ["הסופגנין", "והדובשנין", "ואיסקריטין"]) ∧
    (exemptItems.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 5 = ["זה", "חלוט", "של", "בעלי", "בתים"]) ∧
    (panBread true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PanFriedBreadOfHouseholders
