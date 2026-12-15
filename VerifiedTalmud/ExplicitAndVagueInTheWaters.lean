import VerifiedTalmud.Catalog
/-! 67a:8–9. Part 0 is an explicit clause, part 1 a vague one. One says the verse has an explicit clause and no vague one, the other a vague clause and no explicit one; the first flag selects the first view. By him the permission of water in vessels comes from that clause itself, so it is explicit. -/
namespace Talmud.ExplicitAndVagueInTheWaters
open Catalog

def paragraph8 : List String := ["הי", "סתום", "והי", "מפורש", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "יש", "לו", "מפורש", "ואין", "לו", "סתום", "וחד", "אמר", "אין", "לו", "מפורש", "ויש", "לו", "סתום"]
def paragraph9 : List String := ["מאי", "טעמא", "דמאן", "דאמר", "יש", "לו", "מפורש", "אמר", "לך", "מיניה", "הוא", "דקא", "משתרו", "כלים"]

def words : List String := paragraph8 ++ paragraph9
abbrev has (firstView : Bool) (part : Nat) : Bool := if firstView then decide (part = 0) else decide (part = 1)
abbrev vesselsFromIt (firstView : Bool) : Bool := has firstView 0

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 6).take 2 = ["רב", "אחא"]) else
  if p = «ravina-(i)» then decide ((words.drop 8).take 1 = ["ורבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 16 = ["חד", "אמר", "יש", "לו", "מפורש", "ואין", "לו", "סתום", "וחד", "אמר", "אין", "לו", "מפורש", "ויש", "לו", "סתום"]) ∧
    (has true 0 = true ∧ has true 1 = false ∧ has false 1 = true ∧ has false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 34).take 5 = ["מיניה", "הוא", "דקא", "משתרו", "כלים"]) ∧
    (vesselsFromIt true = true ∧ vesselsFromIt false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExplicitAndVagueInTheWaters
