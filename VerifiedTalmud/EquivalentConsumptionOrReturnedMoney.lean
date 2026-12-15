import VerifiedTalmud.Catalog
/-! 56a:5–6. Order the two channels as replacement food and returned money. Measure both in the same integral currency units. Compare the two remedies before Shmuel’s reply, which only begins here. -/
namespace Talmud.EquivalentConsumptionOrReturnedMoney
open Catalog

def paragraph5 : List String := ["אמר", "מר", "אם", "לקח", "יאכל", "כנגדן", "ואמאי", "יחזרו", "דמיו", "למקומם", "כי", "התם"]
def paragraph6 : List String := ["אמר", "שמואל"]

def words : List String := paragraph5 ++ paragraph6
abbrev obligations (refund : Bool) (price : Nat) := if refund then (0,price) else (price,0)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["אם", "לקח", "יאכל", "כנגדן"]) ∧
    ((obligations false n).1 + (obligations false n).2 = n) := by
  refine ⟨by decide, ?_⟩
  simp [obligations]

theorem consequence (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["ואמאי", "יחזרו", "דמיו", "למקומם", "כי", "התם"] ∧
     (words.drop 12).take 2 = ["אמר", "שמואל"]) ∧
    (obligations true n = obligations false n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [obligations] <;> omega

end Talmud.EquivalentConsumptionOrReturnedMoney
