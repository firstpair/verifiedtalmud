import VerifiedTalmud.Catalog
/-! 48b:1–2. Assume the falling wine will reach the lower press unless intercepted in an impure vessel. Compare the two consequences separately. The response depends on inevitability. Without it, catching the wine changes its final status. -/
namespace Talmud.YehoshuaAndTheDescendingWine
open Catalog

def paragraph1 : List String := ["תרד", "ותטמא", "ואל", "יטמאנה", "ביד", "ור'", "יהושע", "אומר", "אף", "יטמאנה", "ביד"]
def paragraph2 : List String := ["שאני", "התם", "דלטומאה", "קא", "אזלא"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure (direct inevitable : Bool) := direct || inevitable
abbrev lowerLoss (direct : Bool) := !direct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 2 = ["ור'", "יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["תרד", "ותטמא", "ואל", "יטמאנה", "ביד"] ∧
     (words.drop 8).take 3 = ["אף", "יטמאנה", "ביד"]) ∧
    (impure d true = true ∧ (lowerLoss d = false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 11).take 5 = ["שאני", "התם", "דלטומאה", "קא", "אזלא"]) ∧
    (impure true i = impure false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YehoshuaAndTheDescendingWine
