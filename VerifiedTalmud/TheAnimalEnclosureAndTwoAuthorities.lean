import VerifiedTalmud.Catalog
/-! 24a:3. The aligned explanation treats the enclosure as inadequate when further pursuit is necessary. Compare whether capture has already occurred. The baraita is assigned to Rabbi Yehuda and the mishna to the Rabbis. Hold further pursuit fixed. -/
namespace Talmud.TheAnimalEnclosureAndTwoAuthorities
open Catalog

def words : List String := ["בשלמא", "חיה", "אחיה", "לא", "קשיא", "הא", "ר'", "יהודה", "הא", "רבנן"]

abbrev trapped (yehuda pursuitNeeded : Bool) := !(yehuda && pursuitNeeded)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["בשלמא", "חיה", "אחיה", "לא", "קשיא"]) ∧
    (trapped true p ≠ trapped false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["הא", "ר'", "יהודה", "הא", "רבנן"]) ∧
    (trapped true true = false ∧ trapped false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAnimalEnclosureAndTwoAuthorities
