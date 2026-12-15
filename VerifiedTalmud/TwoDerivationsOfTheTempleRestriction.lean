import VerifiedTalmud.Catalog
/-! 38a:9–11. Compare the chosen sanctuary with the outlying areas for the priestly blessing only. Compare the inferred locations, keeping the two scriptural arguments distinct. -/
namespace Talmud.TwoDerivationsOfTheTempleRestriction
open Catalog

def paragraph9 : List String := ["ותניא", "אידך", "כה", "תברכו", "את", "בני", "ישראל", "בשם", "המפורש", "אתה", "אומר", "בשם", "המפורש", "או", "אינו", "אלא", "בכינוי", "ת\"ל", "(במדבר", "ו,", "כז)", "ושמו", "את", "שמי", "שמי", "המיוחד", "לי"]
def paragraph10 : List String := ["יכול", "אף", "בגבולין", "כן", "נאמר", "כאן", "ושמו", "את", "שמי", "ונאמר", "להלן", "(דברים", "יב,", "ה)", "לשום", "את", "שמו", "שם", "מה", "להלן", "בית", "הבחירה", "אף", "כאן", "בבית", "הבחירה"]
def paragraph11 : List String := ["רבי", "יאשיה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(שמות", "כ,", "כא)", "בכל", "המקום", "אשר", "אזכיר", "את", "שמי", "אבוא", "אליך", "בכל", "מקום", "ס\"ד", "אלא", "מקרא", "זה", "מסורס", "הוא", "בכל", "מקום", "אשר", "אבוא", "אליך", "וברכתיך", "שם", "אזכיר", "את", "שמי", "והיכן", "אבוא", "אליך", "וברכתיך", "בבית", "הבחירה", "שם", "אזכיר", "את", "שמי", "בבית", "הבחירה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev analogy (temple : Bool) := temple
abbrev reordered (temple : Bool) := if temple then true else false
abbrev teacher := «rabbi-yoshiah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 53).take 2 = ["רבי", "יאשיה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 27).take 4 = ["יכול", "אף", "בגבולין", "כן"] ∧
     (words.drop 45).take 8 = ["מה", "להלן", "בית", "הבחירה", "אף", "כאן", "בבית", "הבחירה"]) ∧
    (analogy t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 53).take 5 = ["רבי", "יאשיה", "אומר", "אינו", "צריך"] ∧
     (words.drop 75).take 5 = ["אלא", "מקרא", "זה", "מסורס", "הוא"] ∧
     (words.drop 96).take 6 = ["שם", "אזכיר", "את", "שמי", "בבית", "הבחירה"]) ∧
    (teacher = «rabbi-yoshiah» ∧ reordered t = analogy t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoDerivationsOfTheTempleRestriction
