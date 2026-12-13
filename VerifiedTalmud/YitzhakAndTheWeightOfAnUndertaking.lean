import VerifiedTalmud.Catalog
/-! 8a:8. Read the burden image as leaving the person responsible after loss. For a comparison with an object-specific commitment, let loss discharge that commitment only. The balances differ exactly if some loss occurs before complete performance. Under the stated model the extra burden of a personal undertaking is capped at the unfulfilled part of the pledge. Loss beyond that cannot enlarge the gap. -/
namespace Talmud.YitzhakAndTheWeightOfAnUndertaking
open Catalog

def words : List String := ["מאי", "משמע", "א\"ר", "יצחק", "בר", "אבדימי", "כיון", "דאמר", "עלי", "כמאן", "דטעין", "אכתפיה", "דמי:"]

def outstanding (pledged delivered lost : Nat) (personal : Bool) := pledged - (delivered + if personal then 0 else lost)

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 3).take 3 = ["יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (n d l : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 6).take 3 = ["כיון", "דאמר", "עלי"] ∧
     (words.drop 9).take 4 = ["כמאן", "דטעין", "אכתפיה", "דמי:"]) ∧
    (outstanding n d l true ≠ outstanding n d l false ↔ d < n ∧ 0 < l) := by
  refine ⟨by decide, ?_⟩
  simp [outstanding]; omega

theorem consequence (n d l : Nat) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 0).take 2 = ["מאי", "משמע"] ∧
     (words.drop 9).take 4 = ["כמאן", "דטעין", "אכתפיה", "דמי:"]) ∧
    (outstanding n d l true - outstanding n d l false = min l (n-d)) := by
  refine ⟨by decide, ?_⟩
  simp [outstanding]; omega

end Talmud.YitzhakAndTheWeightOfAnUndertaking
