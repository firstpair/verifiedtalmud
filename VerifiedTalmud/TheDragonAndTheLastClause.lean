import VerifiedTalmud.Catalog
/-! 42b:19. Rav Sheshet lists the exception at 42b:14. The question tests a reading about making figures against a case outside the proposed prohibition on making them. Assume the dragon exception and the negative answer supplied at 43a:1. Only the making interpretation generates this contradiction. -/
namespace Talmud.TheDragonAndTheLastClause
open Catalog

def words : List String := ["אי", "בעושה", "אימא", "סיפא", "כל", "הצורות", "מותרות", "חוץ", "מצורת", "דרקון", "ואי", "בעושה", "צורת", "דרקון", "מי", "אסיר", "והכתיב", "(שמות", "כ,", "כג)", "לא", "תעשון", "אתי", "אלהי", "כסף", "ואלהי", "זהב"]

def context42bp14 : List String := ["מנקיט", "רב", "ששת", "חומרי", "מתנייתא", "ותני", "כל", "המזלות", "מותרין", "חוץ", "ממזל", "חמה", "ולבנה", "וכל", "הפרצופין", "מותרין", "חוץ", "מפרצוף", "אדם", "וכל", "הצורות", "מותרות", "חוץ", "מצורת", "דרקון"]
abbrev conflict2115 (making exceptionInList prohibitedToMake : Bool) := making && exceptionInList && !prohibitedToMake
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context42bp14.drop 1).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 10 = ["אי", "בעושה", "אימא", "סיפא", "כל", "הצורות", "מותרות", "חוץ", "מצורת", "דרקון"]) ∧
    (conflict2115 m true p = true ↔ m = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 6 = ["ואי", "בעושה", "צורת", "דרקון", "מי", "אסיר"] ∧
     (words.drop 20).take 7 = ["לא", "תעשון", "אתי", "אלהי", "כסף", "ואלהי", "זהב"]) ∧
    (conflict2115 m true false = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheDragonAndTheLastClause
