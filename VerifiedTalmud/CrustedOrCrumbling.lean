import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:21. The second flag marks a surface that has formed a crust. Ravina has namesakes and is not linked. The third flag marks excrement that has cracked. -/
namespace Talmud.CrustedOrCrumbling
open Catalog

def words : List String := ["אמר", "רבינא", "הוה", "קאימנא", "קמיה", "דרב", "יהודה", "מדפתי", "חזא", "צואה", "אמר", "לי", "עיין", "אי", "קרמו", "פניה", "אי", "לא", "א\"ד", "הכי", "א\"ל", "עיין", "אי", "מפלאי", "אפלויי"]

abbrev test (firstVersion crusted crumbles : Bool) := if firstVersion then crusted else crumbles

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-difti» then decide ((words.drop 6).take 2 = ["יהודה", "מדפתי"]) else
  false

theorem textualCase (c f : Bool) :
    (inPassage «rav-yehudah-of-difti» = true ∧
     (words.drop 12).take 4 = ["עיין", "אי", "קרמו", "פניה"]) ∧
    (test true c f = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

theorem consequence (c f : Bool) :
    (inPassage «rav-yehudah-of-difti» = true ∧
     (words.drop 21).take 4 = ["עיין", "אי", "מפלאי", "אפלויי"]) ∧
    (test false c f = f) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases f <;> decide

end Talmud.CrustedOrCrumbling
