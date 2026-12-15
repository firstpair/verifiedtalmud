import VerifiedTalmud.Catalog
/-! 21b:6. Scattered produce belongs to the finder, although the owner may not yet know it fell from him. The first flag marks scattered produce, the second that the owner knows of the loss. Rav Ukva bar Ḥama (catalog mar-ukva-b-chama, alias רב עוקבא בר חמא) explains that the mishna speaks of what is left on the threshing floor, a loss the owner leaves knowingly. The flag marks such threshing-floor remnants. -/
namespace Talmud.ScatteredProduceAndTheThreshingFloor
open Catalog

def words : List String := ["תא", "שמע", "פירות", "מפוזרין", "הא", "לא", "ידע", "דנפל", "מיניה", "הא", "אמר", "רב", "עוקבא", "בר", "חמא", "הכא", "במכנשתא", "דביזרי", "עסקינן", "דאבידה", "מדעת", "היא"]

abbrev finderKeeps (scattered ownerKnows : Bool) : Bool := scattered && !ownerKnows
abbrev abandoned (p : Person) (floorGleanings : Bool) : Bool := decide (p = «mar-ukva-b-chama») && floorGleanings

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((words.drop 11).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 0).take 4 = ["תא", "שמע", "פירות", "מפוזרין"]) ∧
    (finderKeeps true k = !k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    (inPassage «mar-ukva-b-chama» = true ∧
     (words.drop 9).take 13 = ["הא", "אמר", "רב", "עוקבא", "בר", "חמא", "הכא", "במכנשתא", "דביזרי", "עסקינן", "דאבידה", "מדעת", "היא"]) ∧
    (abandoned «mar-ukva-b-chama» f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ScatteredProduceAndTheThreshingFloor
