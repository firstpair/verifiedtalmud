import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60a:5. For neighbors who omitted a joint eruv, the report Rav Beruna cites to Rav Yehuda changes the answer with one more handbreadth only at a starting width of three. Under Shmuel’s measure as transmitted by Rav Naḥman, subtracting the existing width from four, with a floor of zero, gives a sufficient increase and a lower bound on every sufficient increase. -/
namespace Talmud.BerunaAndTheBalconyThreshold
open Catalog

def words : List String := ["רמי", "ליה", "רב", "ברונא", "לרב", "יהודה", "במעצרתא", "דבי", "רב", "חנינא", "מי", "אמר", "שמואל", "תורת", "מחיצה", "עליו", "והאמר", "רב", "נחמן", "אמר", "שמואל", "אנשי", "מרפסת", "ואנשי", "חצר", "ששכחו", "ולא", "עירבו", "אם", "יש", "לפניה", "דקה", "ארבעה", "אינה", "אוסרת", "ואם", "לאו", "אוסרת"]

def obstructs (width : Nat) := width < 4

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 2).take 2 = ["רב", "ברונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["לרב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["רב", "נחמן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hanina-winepress» then decide ((words.drop 7).take 3 = ["דבי", "רב", "חנינא"]) else
  false

theorem textualCase (w : Nat) :
    (participant «rav-hanina-winepress» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 7 = ["אנשי", "מרפסת", "ואנשי", "חצר", "ששכחו", "ולא", "עירבו"] ∧
     (words.drop 28).take 10 = ["אם", "יש", "לפניה", "דקה", "ארבעה", "אינה", "אוסרת", "ואם", "לאו", "אוסרת"]) ∧
    ((obstructs w ∧ ¬ obstructs (w+1)) ↔ w = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold obstructs
  omega

theorem consequence (w k : Nat) :
    (participant «rav-hanina-winepress» = true) ∧
    ((inPassage «rav-berona» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 28).take 7 = ["אם", "יש", "לפניה", "דקה", "ארבעה", "אינה", "אוסרת"]) ∧
    (¬ obstructs (w + (4-w)) ∧ (¬ obstructs (w+k) → 4-w ≤ k))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold obstructs
  omega

end Talmud.BerunaAndTheBalconyThreshold
