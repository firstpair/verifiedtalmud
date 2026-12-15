import VerifiedTalmud.Catalog
/-! 51b:7–8. Animals and items share numbers: 0 camel and halter, 1 female camel and nose ring, 2 Libyan donkey and muzzle, 3 horse and chain. Each goes out with its own item only. The first flag marks an animal that wears a chain, the second leading it by the chain. They go out and are led with it. -/
namespace Talmud.CamelHalterHorseChain
open Catalog

def paragraph7 : List String := ["מתני׳", "במה", "בהמה", "יוצאה", "ובמה", "אינה", "יוצאה", "יוצא", "הגמל", "באפסר", "ונאקה", "בחטם", "ולובדקים", "בפרומביא", "וסוס", "בשיר"]
def paragraph8 : List String := ["וכל", "בעלי", "השיר", "יוצאין", "בשיר", "ונמשכין", "בשיר."]

def words : List String := paragraph7 ++ paragraph8
abbrev mayGoOut (animal item : Nat) : Bool := animal == item
abbrev led (chainWearer byChain : Bool) : Bool := chainWearer && byChain

theorem textualCase  :
    ((words.drop 7).take 5 = ["יוצא", "הגמל", "באפסר", "ונאקה", "בחטם"]) ∧
    (mayGoOut 0 0 = true ∧ mayGoOut 1 1 = true ∧ mayGoOut 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 19).take 3 = ["יוצאין", "בשיר", "ונמשכין"]) ∧
    (led true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CamelHalterHorseChain
