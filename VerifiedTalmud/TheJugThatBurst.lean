import VerifiedTalmud.Catalog
/-! 40a:16. If grain swells in the rainy season, a closed jug holding it should burst; and there was an incident in which a jug burst. The first flag marks swelling, the second a closed jug. If you wish, say the volume shrank because the grain was compressed rather than because it swelled. -/
namespace Talmud.TheJugThatBurst
open Catalog

def words : List String := ["א\"ל", "רב", "פפא", "לאביי", "א\"כ", "לפקע", "כדא", "הוה", "עובדא", "ופקע", "כדא", "אבע\"א", "משום", "איצצא:"]

abbrev bursts (expands sealed : Bool) : Bool := expands && sealed
abbrev shrinks (expands compressed : Bool) : Bool := compressed && !expands

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 3).take 1 = ["לאביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 6 = ["לפקע", "כדא", "הוה", "עובדא", "ופקע", "כדא"]) ∧
    (bursts true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 12).take 2 = ["משום", "איצצא:"]) ∧
    (shrinks false true = true ∧ shrinks true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheJugThatBurst
