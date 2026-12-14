import VerifiedTalmud.Catalog
/-! 12b:9. Children count as signs of maturity; the first flag marks children, the second the physical signs. On the version that children are better than signs, even Rabbi Yehuda agrees that children suffice whatever the hair. -/
namespace Talmud.ChildrenAsSignsOfMaturity
open Catalog

def words : List String := ["אמר", "רב", "ספרא", "בנים", "הרי", "הם", "כסימנים", "ואית", "דאמרי", "בנים", "עדיפי", "מסימנים", "למאי", "נפקא", "מינה", "דאפילו", "לרבי", "יהודה", "דאמר", "עד", "שירבה", "השחור", "בבנים", "מודה"]

abbrev mature (children signs : Bool) := children || signs

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["ספרא", "בנים"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["יהודה", "דאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["בנים", "הרי", "הם", "כסימנים"]) ∧
    (mature true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 5 = ["עד", "שירבה", "השחור", "בבנים", "מודה"]) ∧
    (mature true h = true ∧ mature false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ChildrenAsSignsOfMaturity
