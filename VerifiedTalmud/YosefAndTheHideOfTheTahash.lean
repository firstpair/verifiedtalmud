import VerifiedTalmud.Catalog
/-! 28a:3. The inference uses the hide’s actual sacred use together with the restriction on eligible hides. An impure source is incompatible with these assumptions only when both are in force. A pure hide need not have been used in sacred work. Both use and nonuse fit the restriction for a pure source, so purity alone cannot recover actual use. -/
namespace Talmud.YosefAndTheHideOfTheTahash
open Catalog

def words : List String := ["גופא", "בעי", "רבי", "אלעזר", "עור", "בהמה", "טמאה", "מהו", "שיטמא", "טומאת", "אהלין", "מאי", "קמיבעיא", "ליה", "אמר", "רב", "אדא", "בר", "אהבה", "תחש", "שהיה", "בימי", "משה", "קמיבעיא", "ליה", "טמא", "היה", "או", "טהור", "היה", "אמר", "רב", "יוסף", "מאי", "תיבעי", "ליה", "תנינא", "לא", "הוכשרו", "למלאכת", "שמים", "אלא", "עור", "בהמה", "טהורה", "בלבד."]

def fits (used pure requirement : Bool) := !requirement || !used || pure

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 2 = ["רב", "יוסף"]) else
  if p = «moses» then decide ((words.drop 22).take 1 = ["משה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (u r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 4 = ["תחש", "שהיה", "בימי", "משה"] ∧
     (words.drop 37).take 9 = ["לא", "הוכשרו", "למלאכת", "שמים", "אלא", "עור", "בהמה", "טהורה", "בלבד."]) ∧
    (fits u false r = false ↔ u = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 7 = ["עור", "בהמה", "טמאה", "מהו", "שיטמא", "טומאת", "אהלין"] ∧
     (words.drop 25).take 5 = ["טמא", "היה", "או", "טהור", "היה"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ u p, fits u p true = true → f p = u) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h false true rfl).symm.trans (h true true rfl); contradiction

end Talmud.YosefAndTheHideOfTheTahash
