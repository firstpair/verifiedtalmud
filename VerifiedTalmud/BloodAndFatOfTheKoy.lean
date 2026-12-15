import VerifiedTalmud.Catalog
/-! 21a:10–11. The first flag says the koy is a doubtful animal, the second that it is a kind of its own. No verse is needed to forbid a doubt, so the verse that includes it treats it as its own kind. The Amora, Rav Adda bar Avin, is not in the catalog, so the module is unnamed. The first flag says the word “every” covers it, the second that it is its own kind. A creature of its own kind is forbidden only through “of every fat”. -/
namespace Talmud.BloodAndFatOfTheKoy
open Catalog

def paragraph10 : List String := ["אמר", "רב", "אדא", "בר", "אבין", "לאתויי", "דמו", "של", "כוי", "מאי", "קסבר", "אי", "קסבר", "כוי", "ספיקא", "הוא", "איצטריך", "קרא", "למיסר", "ספיקא", "אלא", "קסבר", "כוי", "בריה", "בפני", "עצמו", "הוא"]
def paragraph11 : List String := ["אשכחן", "דמו", "חלבו", "מנלן", "(ויקרא", "ז,", "כג)", "מכל", "חלב", "נבלתו", "מנלן", "(דברים", "יד,", "כא)", "מכל", "נבלה"]

def words : List String := paragraph10 ++ paragraph11
abbrev needsVerse (isDoubt independentKind : Bool) : Bool := independentKind && !isDoubt
abbrev fatForbidden (fromEvery independentKind : Bool) : Bool := fromEvery || !independentKind

theorem textualCase (k : Bool) :
    ((words.drop 16).take 4 = ["איצטריך", "קרא", "למיסר", "ספיקא"]) ∧
    (needsVerse true k = false ∧ needsVerse false k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 29).take 7 = ["חלבו", "מנלן", "(ויקרא", "ז,", "כג)", "מכל", "חלב"]) ∧
    (fatForbidden true k = true ∧ fatForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BloodAndFatOfTheKoy
