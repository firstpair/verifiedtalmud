import VerifiedTalmud.Catalog
/-! 48b:3. View 0 is Beit Shammai, view 1 Beit Hillel; the flag says the debt is recorded in a promissory note that stands to be collected. Beit Shammai treat such a debt as already collected. Rav Yosef assigns the baraita on the son who collects with or without an oath to Beit Shammai, view 0. -/
namespace Talmud.RavYosefOnTheCollectibleNote
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "הא", "מני", "בית", "שמאי", "היא", "דאמרי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]

abbrev countsAsCollected (view : Nat) (note : Bool) : Bool := view == 0 && note
abbrev attributes (p : Person) : Option Nat := if p = «rav-yosef-b-chiyya» then some 0 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"]) ∧
    (countsAsCollected 0 n = n ∧ countsAsCollected 1 n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 8 = ["אמר", "רב", "יוסף", "הא", "מני", "בית", "שמאי", "היא"]) ∧
    (attributes «rav-yosef-b-chiyya» = some 0 ∧ countsAsCollected 0 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavYosefOnTheCollectibleNote
