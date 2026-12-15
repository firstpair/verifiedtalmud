import VerifiedTalmud.Catalog
/-! 129b:6–7. Use the aligned explanation of the earlier views. Only the body was wetted. Rava denies preparation through the handle and Yohanan denies unity when lifting fails. Vary the handle and lifting criteria as logical tests without deciding which interpretation Rabbi Shimon intended. -/
namespace Talmud.TwoAccountsOfThePartiallySeveredLimb
open Catalog

def paragraph6 : List String := ["ודילמא", "טעמא", "דר'", "שמעון", "בההיא"]
def paragraph7 : List String := ["אי", "כדרבא", "אי", "כדרבי", "יוחנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev reaches (yohanan handlePrepares liftsTogether : Bool) := if yohanan then liftsTogether else handlePrepares

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 2 = ["דר'", "שמעון"]) else
  if p = «rava» then decide ((words.drop 6).take 1 = ["כדרבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["כדרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ודילמא", "טעמא", "דר'", "שמעון", "בההיא"] ∧
     (words.drop 5).take 5 = ["אי", "כדרבא", "אי", "כדרבי", "יוחנן"]) ∧
    (reaches false false false = false ∧ reaches true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["אי", "כדרבא", "אי", "כדרבי", "יוחנן"]) ∧
    (reaches false h l ≠ reaches true h l ↔ h ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.TwoAccountsOfThePartiallySeveredLimb
