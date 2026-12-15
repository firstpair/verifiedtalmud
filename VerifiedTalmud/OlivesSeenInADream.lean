import VerifiedTalmud.Catalog
/-! 57a:8. The first flag marks that the dream showed the fruit, the second that the olives were small. Small olive fruit signals business that grows and lasts like olives. The first flag marks the fruit, the second the trees. The sign of small fruit applies to fruit only; trees signal many children, as in “your children like olive plants”. -/
namespace Talmud.OlivesSeenInADream
open Catalog

def words : List String := ["הרואה", "זיתים", "בחלום", "זוטרי", "פרי", "ורבי", "וקאי", "עסקיה", "כזיתים", "וה\"מ", "פרי", "אבל", "אילני", "הויין", "ליה", "בנים", "מרובין", "שנאמר", "(תהלים", "קכח,", "ג)", "בניך", "כשתילי", "זיתים", "וגו'", "איכא", "דאמרי", "הרואה", "זית", "בחלום", "שם", "טוב", "יוצא", "לו", "שנאמר", "(ירמיהו", "יא,", "טז)", "זית", "רענן", "יפה", "פרי", "תואר", "קרא", "י\"י", "שמך", "הרואה", "שמן", "זית", "בחלום", "יצפה", "למאור", "תורה", "שנאמר", "(שמות", "כז,", "כ)", "ויקחו", "אליך", "שמן", "זית", "זך", "הרואה", "תמרים", "בחלום", "תמו", "עונותיו", "שנאמר", "(איכה", "ד,", "כב)", "תם", "עונך", "בת", "ציון"]

abbrev businessThrives (sawFruit small : Bool) : Bool := sawFruit && small
abbrev manyChildren (sawFruit sawTrees : Bool) : Bool := sawTrees && !sawFruit

theorem textualCase (s : Bool) :
    ((words.drop 3).take 6 = ["זוטרי", "פרי", "ורבי", "וקאי", "עסקיה", "כזיתים"]) ∧
    (businessThrives true true = true ∧ businessThrives false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 11).take 6 = ["אבל", "אילני", "הויין", "ליה", "בנים", "מרובין"]) ∧
    (manyChildren false true = true ∧ manyChildren true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OlivesSeenInADream
