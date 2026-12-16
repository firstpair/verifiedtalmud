import VerifiedTalmud.Catalog
/-! 8a:2–4. Compare the proposed placement test with Rabbi Shimon’s final fitness reading. Assume intact means otherwise fit. The intervening exchange separately locates the frontplate. The concluding exclusion of breakage limits the sense in which the frontplate always effects acceptance. -/
namespace Talmud.LocationAndFitnessOfTheFrontplate
open Catalog

def paragraph2 : List String := ["ולר\"ש", "דאמר", "תמיד", "מרצה", "והא", "כתיב", "על", "מצחו", "ונשא", "ההוא", "לקבוע", "לו", "מקום", "הוא", "דאתא"]
def paragraph3 : List String := ["ורבי", "יהודה", "לקבוע", "לו", "מקום", "מנא", "ליה", "נפקא", "ליה", "מעל", "מצחו", "ור\"ש", "נמי", "תיפוק", "ליה", "מעל", "מצחו", "אין", "ה\"נ"]
def paragraph4 : List String := ["אלא", "על", "מצחו", "ונשא", "מאי", "עביד", "ליה", "אמר", "לך", "ראוי", "למצח", "מרצה", "שאינו", "ראוי", "למצח", "אינו", "מרצה", "לאפוקי", "נשבר", "הציץ", "דלא", "מרצה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fit107 (broken : Bool) := !broken
abbrev wornTest107 (broken worn : Bool) := fit107 broken && worn

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ולר\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (b w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ולר\"ש", "דאמר", "תמיד", "מרצה"] ∧
     (words.drop 15).take 7 = ["ורבי", "יהודה", "לקבוע", "לו", "מקום", "מנא", "ליה"] ∧
     (words.drop 43).take 3 = ["ראוי", "למצח", "מרצה"]) ∧
    (fit107 b ≠ wornTest107 b w ↔ b = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 46).take 10 = ["שאינו", "ראוי", "למצח", "אינו", "מרצה", "לאפוקי", "נשבר", "הציץ", "דלא", "מרצה"]) ∧
    (fit107 true = false ∧ wornTest107 true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LocationAndFitnessOfTheFrontplate
