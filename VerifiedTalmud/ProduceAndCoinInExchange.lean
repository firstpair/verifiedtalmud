import VerifiedTalmud.Catalog
/-! 28b:8. Neither produce nor a coin; flags: Rav Naḥman’s view, produce, a coin. כר"נ is read as Rav Naḥman, as the English has it. Rav Sheshet’s, under which the mishna’s exchanges are effective. -/
namespace Talmud.ProduceAndCoinInExchange
open Catalog

def words : List String := ["אלא", "אי", "סבר", "לה", "כר\"נ", "דאמר", "פירות", "לא", "עבדי", "חליפין", "ומטבע", "לא", "קני", "במאי", "מוקי", "לה", "על", "כרחך", "כרב", "ששת", "ס\"ל:"]

abbrev exchanges (nahmanView produce coin : Bool) : Bool := !nahmanView || (!produce && !coin)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 2 = ["כר\"נ", "דאמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 18).take 2 = ["כרב", "ששת"]) else
  false

theorem textualCase (p c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 7 = ["פירות", "לא", "עבדי", "חליפין", "ומטבע", "לא", "קני"]) ∧
    (exchanges true true c = false ∧ exchanges true p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 5 = ["על", "כרחך", "כרב", "ששת", "ס\"ל:"]) ∧
    (exchanges false p c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ProduceAndCoinInExchange
