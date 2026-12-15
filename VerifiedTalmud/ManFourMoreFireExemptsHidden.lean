import VerifiedTalmud.Catalog
/-! 5b:8–9. To make him liable for four more payments besides damage, five in all. The first flag marks a concealed object, the second Rabbi Yehuda’s view. Fire is written to exempt concealed items; Rabbi Yehuda holds one liable even for them. Rabbi Yehuda is taken to be Rabbi Yehuda bar Ilai. -/
namespace Talmud.ManFourMoreFireExemptsHidden
open Catalog

def paragraph8 : List String := ["אדם", "לחייבו", "בארבעה", "דברים"]
def paragraph9 : List String := ["אש", "לפטור", "בו", "את", "הטמון", "ולרבי", "יהודה", "דמחייב", "על", "נזקי", "טמון", "באש", "לאתויי", "מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev manPaymentKinds : Nat := 1 + 4
abbrev fireLiable (hidden yehudaView : Bool) : Bool := !hidden || yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 3 = ["ולרבי", "יהודה", "דמחייב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["אדם", "לחייבו", "בארבעה", "דברים"]) ∧
    (manPaymentKinds = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["אש", "לפטור", "בו", "את", "הטמון"]) ∧
    (fireLiable true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ManFourMoreFireExemptsHidden
