import VerifiedTalmud.Catalog
/-! 107b:22. Record the stated attribution. Let n count the shirts owned. The permission to launder on the intermediate festival days is tied to having only one. -/
namespace Talmud.SingleShirtWashing
open Catalog

def words : List String := ["ולטעמיך", "הא", "דאמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "מי", "שאין", "לו", "אלא", "חלוק", "אחד", "מותר", "לכבסו", "בחולו", "של", "מועד", "יאמרו"]

abbrev inNameOf (p : Person) : Option Person := if p = «rabbi-assi» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 4).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["דאמר", "רבי", "אסי", "אמר", "רבי", "יוחנן"]) ∧
    (inNameOf «rabbi-assi» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 11 = ["מי", "שאין", "לו", "אלא", "חלוק", "אחד", "מותר", "לכבסו", "בחולו", "של", "מועד"]) ∧
    (n = 1 → ¬ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SingleShirtWashing
