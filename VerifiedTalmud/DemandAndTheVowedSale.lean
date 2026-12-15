import VerifiedTalmud.Catalog
/-! 31b:1. Restrict attention to ordinary goods in the mishna and goods in high demand in Shmuel’s case. Exclude slow-selling goods and changes to the fixed price. -/
namespace Talmud.DemandAndTheVowedSale
open Catalog

def words : List String := ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"]

inductive Gain where | neither | buyer deriving DecidableEq
abbrev gain (keen : Bool) : Gain := if keen then .buyer else .neither

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["ודשמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["מתניתין", "בזבינא", "מיצעא", "ודשמואל", "בזבינא", "חריפא"]) ∧
    (gain false = .neither ∧ gain true = .buyer) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 3 = ["ודשמואל", "בזבינא", "חריפא"]) ∧
    (gain a = gain b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DemandAndTheVowedSale
