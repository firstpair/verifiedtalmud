import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12a:5. The flags record that Cyrus builds the Temple and that he gathers the exiles. The expectation is fulfilled only with both. The first flag says the gathering of the exiles was expected, the second that Cyrus brought it about. He only permitted whoever wished to go up. -/
namespace Talmud.CyrusAndTheAscentFromExile
open Catalog

def words : List String := ["דרש", "רב", "נחמן", "בר", "רב", "חסדא", "מאי", "דכתיב", "(ישעיהו", "מה,", "א)", "כה", "אמר", "ה'", "למשיחו", "לכורש", "אשר", "החזקתי", "בימינו", "וכי", "כורש", "משיח", "היה", "אלא", "א\"ל", "הקב\"ה", "למשיח", "קובל", "אני", "לך", "על", "כורש", "אני", "אמרתי", "הוא", "יבנה", "ביתי", "ויקבץ", "גליותי", "והוא", "אמר", "(עזרא", "א,", "ג)", "מי", "בכם", "מכל", "עמו", "ויעל:"]

abbrev fulfilled (builds gathers : Bool) := builds && gathers
abbrev complaint (expected granted : Bool) := expected && !granted

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-hisda» then decide ((words.drop 0).take 6 = ["דרש", "רב", "נחמן", "בר", "רב", "חסדא"]) else
  if p = «cyrus» then decide ((words.drop 14).take 3 = ["למשיחו", "לכורש", "אשר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["(ישעיהו"]) else
  if p = «ezra» then decide ((words.drop 41).take 1 = ["(עזרא"]) else
  false

theorem textualCase (b g : Bool) :
    (participant «isaiah» = true ∧
     participant «ezra» = true) ∧
    ((inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «cyrus» = true ∧
     (words.drop 34).take 5 = ["הוא", "יבנה", "ביתי", "ויקבץ", "גליותי"]) ∧
    (fulfilled b g = true ↔ b = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

theorem consequence (g : Bool) :
    (participant «isaiah» = true ∧
     participant «ezra» = true) ∧
    ((inPassage «rav-nahman-b-hisda» = true ∧
     inPassage «cyrus» = true ∧
     (words.drop 44).take 4 = ["מי", "בכם", "מכל", "עמו"]) ∧
    (complaint true g = true ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.CyrusAndTheAscentFromExile
