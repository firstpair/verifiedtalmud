import VerifiedTalmud.Catalog
/-! 72a:13. Rabbi Hama bar Hanina reads serad as sarid, a remnant. At 72b:1 the remnant survives only because of the atonement of the vestments. Without the vestments no remnant would survive. -/
namespace Talmud.GarmentsForTheRemnant
open Catalog

def words : List String := ["אמר", "חמא", "בר", "חנינא", "מאי", "דכתיב", "(שמות", "לה,", "יט)", "את", "בגדי", "השרד", "לשרת", "בקודש"]

abbrev remnant2183 (vestments : Bool) := vestments

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 3 = ["חמא", "בר", "חנינא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 9).take 5 = ["את", "בגדי", "השרד", "לשרת", "בקודש"]) ∧
    (remnant2183 v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 4).take 8 = ["מאי", "דכתיב", "(שמות", "לה,", "יט)", "את", "בגדי", "השרד"]) ∧
    (remnant2183 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentsForTheRemnant
