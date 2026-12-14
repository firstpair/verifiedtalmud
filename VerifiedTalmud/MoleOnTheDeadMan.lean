import VerifiedTalmud.Catalog
/-! 120a:14–15. The flags record that marks are valid by Torah law and that such a mole is common among a man’s peers. Abaye takes the mole as uncommon. Everyone agrees that marks are biblical; the dispute is whether the mole is common among his peers. -/
namespace Talmud.MoleOnTheDeadMan
open Catalog

def paragraph14 : List String := ["אמר", "אביי", "לא", "קשיא", "הא", "רבי", "אליעזר", "בן", "מהבאי", "הא", "רבנן", "דתניא", "אין", "מעידין", "על", "השומא", "ר'", "אליעזר", "בן", "מהבאי", "אומר", "מעידין", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "סימנין", "דאורייתא", "ומר", "סבר", "סימנין", "דרבנן"]
def paragraph15 : List String := ["אמר", "רבא", "דכולי", "עלמא", "סימנין", "דאורייתא", "הכא", "בשומא", "מצויה", "בבן", "גילו", "קמיפלגי", "מר", "סבר", "שומא", "מצויה", "בבן", "גילו", "ומר", "סבר", "אינה", "מצויה", "בבן", "גילו"]

def words : List String := paragraph14 ++ paragraph15
abbrev testify (marksBiblical moleCommon : Bool) := marksBiblical && !moleCommon

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rava» then decide ((words.drop 34).take 3 = ["אמר", "רבא", "דכולי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 8 = ["דמר", "סבר", "סימנין", "דאורייתא", "ומר", "סבר", "סימנין", "דרבנן"]) ∧
    (testify m false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 5 = ["בשומא", "מצויה", "בבן", "גילו", "קמיפלגי"]) ∧
    (testify true c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MoleOnTheDeadMan
