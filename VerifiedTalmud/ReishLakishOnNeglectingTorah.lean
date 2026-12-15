import VerifiedTalmud.Catalog
/-! 99a:13–14. The mnemonic “nullified, sinned, forgot” lists three statements of Reish Lakish (rabbi-shimon-b-lakish). Reish Lakish: sometimes neglect of the Torah is its foundation, as the English and the mnemonic “nullified” indicate. The flags mark neglect and its being for a mitzva. -/
namespace Talmud.ReishLakishOnNeglectingTorah
open Catalog

def paragraph13 : List String := ["(סימ\"ן", "ביט\"ל", "סר\"ח", "ושכ\"ח)"]
def paragraph14 : List String := ["אמר", "ריש", "לקיש", "פעמים"]

def words : List String := paragraph13 ++ paragraph14
abbrev statements (p : Person) : Nat := if p = «rabbi-shimon-b-lakish» then 3 else 0
abbrev sometimes (neglect forMitzva : Bool) : Bool := neglect && forMitzva

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 3 = ["ביט\"ל", "סר\"ח", "ושכ\"ח)"]) ∧
    (statements «rabbi-shimon-b-lakish» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 4 = ["אמר", "ריש", "לקיש", "פעמים"]) ∧
    (sometimes n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ReishLakishOnNeglectingTorah
