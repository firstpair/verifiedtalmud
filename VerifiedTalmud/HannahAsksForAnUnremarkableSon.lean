import VerifiedTalmud.Catalog
/-! 31b:18. Rav Dimi lists four pairs: tall and short, small and fat, white and red, wise and foolish; each pair has two extremes. A son who stands out in neither direction; flags: too much, too little of a trait. -/
namespace Talmud.HannahAsksForAnUnremarkableSon
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "לא", "ארוך", "ולא", "גוץ", "ולא", "קטן", "ולא", "אלם", "ולא", "צחור", "ולא", "גיחור", "ולא", "חכם", "ולא", "טפש:"]

abbrev extremes (pairs : Nat) : Nat := 2 * pairs
abbrev ordinary (tooMuch tooLittle : Bool) : Bool := !tooMuch && !tooLittle

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     (words.drop 5).take 4 = ["לא", "ארוך", "ולא", "גוץ"]) ∧
    (extremes 4 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 13).take 4 = ["ולא", "צחור", "ולא", "גיחור"]) ∧
    (ordinary a b = !(a || b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HannahAsksForAnUnremarkableSon
