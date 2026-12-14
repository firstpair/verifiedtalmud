import VerifiedTalmud.Catalog
/-! 61a:12–13. A true flag marks the people of Gader. The ruling is attributed to Rabbi, whose name is abbreviated in the text. A true flag reads the word as an enactment, made because the people of Gader harassed those of Ḥamtan. -/
namespace Talmud.GaderGoesDownToHamtan
open Catalog

def paragraph12 : List String := ["אמר", "רב", "יוסף", "מנא", "אמינא", "לה", "דתניא", "התיר", "ר'", "שיהו", "בני", "גדר", "יורדין", "לחמתן", "ואין", "בני", "חמתן", "עולין", "לגדר", "מאי", "טעמא", "לאו", "משום", "דהני", "עבוד", "דקה", "והני", "לא", "עבוד", "דקה"]
def paragraph13 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "טטרוגי", "מטטרגי", "להו", "בני", "גדר", "לבני", "חמתן", "ומאי", "התיר", "התקין"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayGo (fromGader : Bool) := fromGader
abbrev leniency (enactment : Bool) := !enactment

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  if p = «rav-dimi» then decide ((words.drop 33).take 1 = ["דימי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 9).take 10 = ["שיהו", "בני", "גדר", "יורדין", "לחמתן", "ואין", "בני", "חמתן", "עולין", "לגדר"]) ∧
    (mayGo g ≠ mayGo (!g)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 42).take 3 = ["ומאי", "התיר", "התקין"]) ∧
    (leniency e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GaderGoesDownToHamtan
