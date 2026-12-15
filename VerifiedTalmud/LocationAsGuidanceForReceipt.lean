import VerifiedTalmud.Catalog
/-! 65b:2. The agent could already receive the document elsewhere if the place is guidance. Possible receipt suffices for the restriction on teruma. Hold every other condition for receipt fixed. This concerns possibility alone. -/
namespace Talmud.LocationAsGuidanceForReceipt
open Catalog

def words : List String := ["ורבי", "אלעזר", "אוסר", "מיד:", "פשיטא", "דהא", "מראה", "מקום", "היא", "לו"]

abbrev possibleReceipt (guide reached : Bool) := guide || reached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 0).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 4 = ["ורבי", "אלעזר", "אוסר", "מיד:"] ∧
     (words.drop 6).take 4 = ["מראה", "מקום", "היא", "לו"]) ∧
    (possibleReceipt g false = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 6).take 4 = ["מראה", "מקום", "היא", "לו"]) ∧
    (possibleReceipt true r ≠ possibleReceipt false r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LocationAsGuidanceForReceipt
