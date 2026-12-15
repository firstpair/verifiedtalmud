import VerifiedTalmud.Catalog
/-! 58b:5–6. The flag says the ladder is the large fixed Tyrian kind. The small Egyptian ladder does not establish a holding; the Tyrian does. First flag: a head fits; second: it has a frame; third: Rabbi Yehuda’s view. For the first tanna only a window a head fits through counts; for Rabbi Yehuda a frame suffices. -/
namespace Talmud.EgyptianAndTyrianWindows
open Catalog

def paragraph5 : List String := ["סולם", "המצרי", "אין", "לו", "חזקה", "ולצורי", "יש", "לו", "חזקה"]
def paragraph6 : List String := ["חלון", "המצרית", "אין", "לה", "חזקה", "ולצורית", "יש", "לה", "חזקה", "איזו", "היא", "חלון", "המצרית", "כל", "שאין", "ראשו", "של", "אדם", "יכול", "ליכנס", "לתוכה", "רבי", "יהודה", "אומר", "אם", "יש", "לה", "מלבן", "אף", "על", "פי", "שאין", "ראשו", "של", "אדם", "יכול", "ליכנס", "לתוכה", "הרי", "זו", "חזקה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev hasHolding (fixed : Bool) : Bool := fixed
abbrev windowHolding (headFits hasFrame yehudaView : Bool) : Bool := headFits || (yehudaView && hasFrame)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["סולם", "המצרי", "אין", "לו", "חזקה", "ולצורי", "יש", "לו", "חזקה"]) ∧
    (hasHolding true = true ∧ hasHolding false = false ∧ windowHolding false true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (f y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 14 = ["אם", "יש", "לה", "מלבן", "אף", "על", "פי", "שאין", "ראשו", "של", "אדם", "יכול", "ליכנס", "לתוכה"]) ∧
    (windowHolding true f y = true ∧ windowHolding false true true = true ∧ windowHolding false true false = false ∧ windowHolding false false y = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases y <;> decide

end Talmud.EgyptianAndTyrianWindows
