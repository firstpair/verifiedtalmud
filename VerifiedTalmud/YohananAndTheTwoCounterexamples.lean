import VerifiedTalmud.Catalog
/-! 46a:7–9. A mountain is attached, an animal alive. The combined property of being attached or living holds of each example but fails precisely for something with neither characteristic. The two examples agree with the proposed conclusion but do not logically determine the missing case. An additional shared principle such as the absence of human intervention is needed for that inference. -/
namespace Talmud.YohananAndTheTwoCounterexamples
open Catalog

def paragraph7 : List String := ["איתמר", "אבני", "הר", "שנדלדלו", "בני", "רבי", "חייא", "ורבי", "יוחנן", "חד", "אמר", "אסורות", "וחד", "אמר", "מותרות", "מ\"ט", "דמ\"ד", "מותרות", "כהר", "מה", "הר", "שאין", "בו", "תפיסת", "ידי", "אדם", "ומותר", "אף", "הני", "שאין", "בהן", "תפיסת", "ידי", "אדם", "ומותרין"]
def paragraph8 : List String := ["מה", "להר", "שכן", "מחובר", "בהמה", "תוכיח"]
def paragraph9 : List String := ["מה", "לבהמה", "שכן", "בעלת", "חיים", "הר", "יוכיח"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def feature (attached living : Bool) := attached || living

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 4).take 3 = ["בני", "רבי", "חייא"]) else
  false

theorem textualCase (a l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 35).take 4 = ["מה", "להר", "שכן", "מחובר"] ∧
     (words.drop 39).take 2 = ["בהמה", "תוכיח"] ∧
     (words.drop 41).take 5 = ["מה", "לבהמה", "שכן", "בעלת", "חיים"] ∧
     (words.drop 46).take 2 = ["הר", "יוכיח"]) ∧
    ((feature true false = true ∧ feature false true = true ∧ feature a l = false) ↔ a = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 7 = ["מה", "הר", "שאין", "בו", "תפיסת", "ידי", "אדם"] ∧
     (words.drop 27).take 7 = ["אף", "הני", "שאין", "בהן", "תפיסת", "ידי", "אדם"]) ∧
    (¬ ∀ f : Bool → Bool → Bool, f true false = true → f false true = true → f false false = true) := by
  refine ⟨by decide, ?_⟩
  intro h; have e := h feature rfl rfl; contradiction

end Talmud.YohananAndTheTwoCounterexamples
