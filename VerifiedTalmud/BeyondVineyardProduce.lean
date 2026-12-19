import VerifiedTalmud.Catalog
/-! 35a:8. Restrict the model to the proposed source for a blessing on enjoyment. Both formulations agree on vineyard produce. The next answer generalizes from enjoyment. Precisely an enjoyable item outside the vineyard gains coverage under the proposed analogy. -/
namespace Talmud.BeyondVineyardProduce
open Catalog

def words : List String := ["אשכחן", "כרם", "שאר", "מינין", "מנין"]

def context35ap9 : List String := ["דיליף", "מכרם", "מה", "כרם", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"]
def covered (extendRule vineyard benefit : Bool) :=
  benefit && (vineyard || extendRule)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 2 = ["אשכחן", "כרם"]) ∧
    ((context35ap9.drop 2).take 12 = ["מה", "כרם", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"] ∧ (covered true true b = covered false true b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v b : Bool) :
    ((words.drop 2).take 3 = ["שאר", "מינין", "מנין"]) ∧
    ((context35ap9.drop 2).take 12 = ["מה", "כרם", "דבר", "שנהנה", "וטעון", "ברכה", "אף", "כל", "דבר", "שנהנה", "טעון", "ברכה"] ∧ (covered true v b ≠ covered false v b ↔ v = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

end Talmud.BeyondVineyardProduce
