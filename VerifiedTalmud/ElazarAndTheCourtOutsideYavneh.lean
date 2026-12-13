import VerifiedTalmud.Catalog
/-! 29b:14–15. List three scopes in order of inclusion, from Yavneh alone through a standing court to an occasional one. Only a temporary court outside the first two categories separates the last two. A standing court away from Yavneh gives the same affirmative answer under the two wider readings and a negative answer under the narrowest. -/
namespace Talmud.ElazarAndTheCourtOutsideYavneh
open Catalog

def paragraph14 : List String := ["אמר", "רבי", "אלעזר", "לא", "התקין", "רבן", "יוחנן", "בן", "זכאי", "אלא", "ביבנה", "בלבד", "אמרו", "לו", "אחד", "יבנה", "ואחד", "כל", "מקום", "שיש", "בו", "ב\"ד:", "אמרו", "לו", "היינו", "ת\"ק"]
def paragraph15 : List String := ["איכא", "בינייהו", "בי", "דינא", "דאקראי:"]

def words : List String := paragraph14 ++ paragraph15
def scope (yavneh permanent occasional : Bool) : List Bool := [yavneh, yavneh || permanent, yavneh || permanent || occasional]

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 5).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (y p o : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 3 = ["אלא", "ביבנה", "בלבד"] ∧
     (words.drop 16).take 6 = ["ואחד", "כל", "מקום", "שיש", "בו", "ב\"ד:"] ∧
     (words.drop 28).take 3 = ["בי", "דינא", "דאקראי:"]) ∧
    (scope y p o = [false,false,true] ↔ y = false ∧ p = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases p <;> cases o <;> decide

theorem consequence (y p o : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 2 = ["היינו", "ת\"ק"] ∧
     (words.drop 26).take 5 = ["איכא", "בינייהו", "בי", "דינא", "דאקראי:"]) ∧
    (scope y p o = [false,true,true] ↔ y = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases p <;> cases o <;> decide

end Talmud.ElazarAndTheCourtOutsideYavneh
