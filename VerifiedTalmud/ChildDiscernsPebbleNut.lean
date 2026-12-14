import VerifiedTalmud.Catalog
/-! 42b:3. The first flag says he can eat an olive-bulk of roast meat, the second that he can tell food from what is not food, the third takes Rabbi Yehuda’s view. The first Tanna requires only the olive-bulk, “each man according to his eating”. The child must be able to choose food: given a pebble he throws it away, given a nut he takes it. -/
namespace Talmud.ChildDiscernsPebbleNut
open Catalog

def words : List String := ["יכול", "לאכול", "כזית", "צלי", "שוחטין", "עליו", "את", "הפסח", "שנאמר", "(שמות", "יב,", "ד)", "איש", "לפי", "אכלו", "רבי", "יהודה", "אומר", "עד", "שיכול", "לברר", "אכילה", "כיצד", "נותנין", "לו", "צרור", "וזורקו", "אגוז", "ונוטלו:"]

abbrev pesachForChild (eatsOlive discerns yehudaView : Bool) : Bool := eatsOlive && (!yehudaView || discerns)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 4 = ["רבי", "יהודה", "אומר", "עד"]) else
  false

theorem textualCase (d y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["יכול", "לאכול", "כזית", "צלי", "שוחטין", "עליו", "את", "הפסח"]) ∧
    (pesachForChild true d false = true ∧ pesachForChild false d y = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 5 = ["נותנין", "לו", "צרור", "וזורקו", "אגוז"]) ∧
    (pesachForChild true false true = false ∧ pesachForChild true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildDiscernsPebbleNut
