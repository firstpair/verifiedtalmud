import VerifiedTalmud.Catalog
/-! 94a:6. The first flag marks a monetary matter, the second Rabbi Yehuda’s view. In money matters he upholds such a condition. It is Rabbi Yehuda, and the latter clause speaks of a matter not of money, where the condition is void; ר"מ is Rabbi Meir. -/
namespace Talmud.MonetaryConditionsForYehuda
open Catalog

def words : List String := ["ומי", "מצית", "מוקמת", "לה", "כר'", "יהודה", "אימא", "סיפא", "כל", "המתנה", "על", "מה", "שכתוב", "בתורה", "תנאו", "בטל", "אתאן", "לר\"מ", "הא", "לא", "קשיא", "לעולם", "ר'", "יהודה", "היא", "וסיפא", "בדבר", "שאינו", "של", "ממון"]

abbrev conditionValid (monetary followsYehuda : Bool) : Bool := followsYehuda && monetary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["כר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["ומי", "מצית", "מוקמת", "לה", "כר'", "יהודה"]) ∧
    (conditionValid true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 9 = ["לעולם", "ר'", "יהודה", "היא", "וסיפא", "בדבר", "שאינו", "של", "ממון"]) ∧
    (conditionValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonetaryConditionsForYehuda
