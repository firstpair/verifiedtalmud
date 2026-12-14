import VerifiedTalmud.Catalog
/-! 62b:18. The flags mark that she curses over her jewelry and that he can afford it but does not provide it. Cursing over other matters is not meant. Only when he has the means and does not provide them; without means it is not counted. -/
namespace Talmud.WifeWhoCursesOverJewelry
open Catalog

def words : List String := ["ושאשתו", "מקללתו", "בפניו", "אמר", "רבא", "על", "עסקי", "תכשיטיה", "וה\"מ", "הוא", "דאית", "ליה", "ולא", "עביד:"]

abbrev counted (aboutJewelry hasMeansButDoesNot : Bool) : Bool := aboutJewelry && hasMeansButDoesNot

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 3 = ["אמר", "רבא", "על"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["על", "עסקי", "תכשיטיה"]) ∧
    (counted false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (j : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["הוא", "דאית", "ליה", "ולא"]) ∧
    (counted true true = true ∧ counted j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.WifeWhoCursesOverJewelry
