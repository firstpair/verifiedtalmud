import VerifiedTalmud.Catalog
/-! 24b:10. Use a two-place model of this town and yard. The same endpoint means that the movement stays within one area. Aha and Ravina are named without assigning the stricter ruling. Leave the numbered identity of Ravina open. -/
namespace Talmud.TownAndYardInBothDirections
open Catalog

def words : List String := ["הלכך", "טלטולי", "במתא", "גופה", "שרי", "טלטולי", "ברחבה", "גופה", "שרי", "ממתא", "לרחבה", "ומרחבה", "למתא", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי"]

abbrev participant := «rav-aha»
abbrev carry (permitsCrossing startTown endTown : Bool) := (startTown == endTown) || permitsCrossing

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 15).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 1).take 8 = ["טלטולי", "במתא", "גופה", "שרי", "טלטולי", "ברחבה", "גופה", "שרי"]) ∧
    (carry p t t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p a b : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 9).take 13 = ["ממתא", "לרחבה", "ומרחבה", "למתא", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אסר", "וחד", "שרי"]) ∧
    (participant = «rav-aha» ∧ carry p a b = carry p b a ∧ (carry true a b ≠ carry false a b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases b <;> decide

end Talmud.TownAndYardInBothDirections
