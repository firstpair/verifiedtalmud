import VerifiedTalmud.Catalog
/-! 28b:11. Let s be the measure of one organ and h half of it. The teaching disqualifies the slaughter even so, which shows that total measure alone is not its criterion. The flags record cutting the gullet and cutting the veins. -/
namespace Talmud.TwoHalfSigns
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "חסדא", "שחט", "שני", "חצאי", "סימנין", "בעוף", "פסול", "ואין", "צריך", "לומר", "בבהמה", "רבי", "יהודה", "אומר", "בעוף", "עד", "שישחוט", "את", "הוושט", "ואת", "הוורידין:"]

abbrev yehudaValid (gullet veins : Bool) := gullet && veins

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 1 = ["יהודה"]) else
  false

theorem textualCase (h s a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 6 = ["שחט", "שני", "חצאי", "סימנין", "בעוף", "פסול"]) ∧
    (2*h = s → a = h → b = h → a + b = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["עד", "שישחוט", "את", "הוושט", "ואת", "הוורידין:"]) ∧
    (yehudaValid g v = true ↔ g = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases v <;> decide

end Talmud.TwoHalfSigns
