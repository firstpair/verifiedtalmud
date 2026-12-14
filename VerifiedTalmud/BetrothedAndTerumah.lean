import VerifiedTalmud.Catalog
/-! 57b:11–12. By Torah law she may; the second flag marks the rabbinic decree. The second flag marks that the groom sets aside a place for her. -/
namespace Talmud.BetrothedAndTerumah
open Catalog

def paragraph11 : List String := ["הגיע", "זמן", "ולא", "נישאו:", "אמר", "עולא", "דבר", "תורה", "ארוסה", "בת", "ישראל", "אוכלת", "בתרומה", "שנאמר", "(ויקרא", "כב,", "יא)", "וכהן", "כי", "יקנה", "נפש", "קנין", "כספו", "והאי", "נמי", "קנין", "כספו", "הוא", "מה", "טעם", "אמרו", "אינה", "אוכלת", "שמא", "ימזגו", "לה", "כוס", "בבית", "אביה", "ותשקה", "לאחיה", "ולאחותה"]
def paragraph12 : List String := ["אי", "הכי", "הגיע", "זמן", "ולא", "נישאו", "נמי", "התם", "דוכתא", "מייחד", "לה"]

def words : List String := paragraph11 ++ paragraph12
abbrev eats (torahLaw decree : Bool) := torahLaw && !decree
abbrev concern (fathersHouse setPlace : Bool) := fathersHouse && !setPlace

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 5).take 1 = ["עולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 8).take 5 = ["ארוסה", "בת", "ישראל", "אוכלת", "בתרומה"]) ∧
    (eats true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 50).take 3 = ["דוכתא", "מייחד", "לה"]) ∧
    (concern true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BetrothedAndTerumah
