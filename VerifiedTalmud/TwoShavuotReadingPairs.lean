import VerifiedTalmud.Catalog
/-! 31a:8. The first pairs Seven Weeks with Habakkuk. The second pairs In the Third Month with Ezekiel’s chariot vision. Prophet names identify the books in the citation. The order reverses while each Torah reading retains its companion reading. -/
namespace Talmud.TwoShavuotReadingPairs
open Catalog

def words : List String := ["בעצרת", "(דברים", "טז,", "ט)", "שבעה", "שבועות", "ומפטירין", "(חבקוק", "ג,", "א)", "בחבקוק", "אחרים", "אומרים", "(שמות", "יט,", "א)", "בחדש", "השלישי", "ומפטירין", "(יחזקאל", "א,", "א)", "במרכבה", "והאידנא", "דאיכא", "תרי", "יומי", "עבדינן", "כתרוייהו", "ואיפכא"]

inductive Reading where | weeks | thirdMonth deriving DecidableEq
abbrev proposed := [(Reading.weeks,«habakkuk»),(Reading.thirdMonth,«ezekiel»)]
abbrev observed := proposed.reverse

def inPassage (p : Person) : Bool :=
  if p = «habakkuk» then decide ((words.drop 10).take 1 = ["בחבקוק"]) else
  if p = «ezekiel» then decide ((words.drop 19).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «habakkuk» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 4).take 3 = ["שבעה", "שבועות", "ומפטירין"] ∧
     (words.drop 16).take 3 = ["בחדש", "השלישי", "ומפטירין"]) ∧
    (proposed.head? = some (.weeks,«habakkuk») ∧ proposed.getLast? = some (.thirdMonth,«ezekiel»)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «habakkuk» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 23).take 7 = ["והאידנא", "דאיכא", "תרי", "יומי", "עבדינן", "כתרוייהו", "ואיפכא"]) ∧
    (observed = [(.thirdMonth,«ezekiel»),(.weeks,«habakkuk»)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoShavuotReadingPairs
