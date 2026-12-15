import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:10. The flags mark disease in one kidney, its having reached the vital part and the view of the West. Without the West’s condition, disease in one kidney alone makes the animal a tereifa. With the same flags: in Eretz Yisrael they say the animal is a tereifa only when the disease has reached the vital part. -/
namespace Talmud.RakhishOnOneDiseasedKidney
open Catalog

def words : List String := ["ניטלו", "הכליות:", "אמר", "רכיש", "בר", "פפא", "משמיה", "דרב", "לקתה", "בכוליא", "אחת", "טרפה", "אמרי", "במערבא", "והוא", "דמטאי", "לקותא"]

abbrev tereifa (diseasedKidney reached westView : Bool) := diseasedKidney && (!westView || reached)

def inPassage (p : Person) : Bool :=
  if p = «rakhish-b-pappa» then decide ((words.drop 3).take 3 = ["רכיש", "בר", "פפא"]) else
  if p = «rav» then decide ((words.drop 7).take 1 = ["דרב"]) else
  false

theorem textualCase (r w : Bool) :
    (inPassage «rakhish-b-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 4 = ["לקתה", "בכוליא", "אחת", "טרפה"]) ∧
    (tereifa true r false = true ∧ tereifa false r w = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rakhish-b-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 5 = ["אמרי", "במערבא", "והוא", "דמטאי", "לקותא"]) ∧
    (tereifa true false true = false ∧ tereifa true true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RakhishOnOneDiseasedKidney
