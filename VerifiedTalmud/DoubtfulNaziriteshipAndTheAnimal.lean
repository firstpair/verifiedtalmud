import VerifiedTalmud.Catalog
/-! 13a:7–8. View 1 is the stringent one and view 2 the lenient one of Rabbi Yehuda. The stringent view’s author is abbreviated in the paragraph and is not linked. If the animal is consecrated, shearing it and working with it are forbidden. The question stands unresolved. -/
namespace Talmud.DoubtfulNaziriteshipAndTheAnimal
open Catalog

def paragraph7 : List String := ["אליבא", "דמאן", "אי", "אליבא", "דר\"ש", "מאי", "תיבעי", "ליה", "הא", "אמר", "ר\"ש", "ספק", "נזירות", "להחמיר", "ואלא", "אליבא", "דרבי", "יהודה", "דאמר", "ספק", "נזירות", "להקל", "מאי", "קדוש", "או", "לא", "קדוש"]
def paragraph8 : List String := ["מאי", "נ\"מ", "לגיזתו", "ולעבוד", "בו", "תיקו"]

def words : List String := paragraph7 ++ paragraph8
abbrev strict (view : Nat) (doubt : Bool) := doubt && view == 1
abbrev forbiddenUse (consecrated shearOrWork : Bool) := consecrated && shearOrWork

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 3 = ["ספק", "נזירות", "להחמיר"] ∧
     (words.drop 19).take 3 = ["ספק", "נזירות", "להקל"]) ∧
    (strict 1 true = true ∧ strict 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 4 = ["לגיזתו", "ולעבוד", "בו", "תיקו"]) ∧
    (forbiddenUse c w = true ↔ (c = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.DoubtfulNaziriteshipAndTheAnimal
