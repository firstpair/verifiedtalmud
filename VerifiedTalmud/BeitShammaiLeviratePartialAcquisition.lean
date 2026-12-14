import VerifiedTalmud.Catalog
/-! 29b:16. Only that a bill of divorce alone does not release her; she also needs ḥalitza. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat, who reports Beit Shammai’s view. The yavam annuls them jointly with her father, so both must act. -/
namespace Talmud.BeitShammaiLeviratePartialAcquisition
open Catalog

def words : List String := ["ולר\"א", "דאמר", "מאמר", "לב\"ש", "אינו", "קונה", "אלא", "לדחות", "לצרה", "בלבד", "אמאי", "מיפר", "בשותפות", "אמר", "לך", "ר'", "אלעזר", "אימר", "דאמרי", "אנא", "אינו", "קונה", "אלא", "לדחות", "לצרה", "בלבד", "דלא", "סגי", "לה", "בגיטא", "אלא", "בעי", "נמי", "חליצה", "להפר", "נדריה", "מי", "אמרינן"]

abbrev released (get halitza : Bool) : Bool := get && halitza
abbrev annulled (yavam father : Bool) : Bool := yavam && father

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 4 = ["אלעזר", "אימר", "דאמרי", "אנא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 8 = ["דלא", "סגי", "לה", "בגיטא", "אלא", "בעי", "נמי", "חליצה"]) ∧
    (released true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 10).take 3 = ["אמאי", "מיפר", "בשותפות"]) ∧
    (annulled y f = true ↔ y = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases f <;> decide

end Talmud.BeitShammaiLeviratePartialAcquisition
