import VerifiedTalmud.Catalog
/-! 32a:23. Each question about the unusual term is followed by one answer, the last from Abaye. The flag records the onset of the affliction. The model marks only the stated limit of the prayer. -/
namespace Talmud.MosesPrayerFever
open Catalog

def words : List String := ["ויחל", "משה", "את", "פני", "ה'", "תניא", "רבי", "אליעזר", "הגדול", "אומר", "מלמד", "שעמד", "משה", "בתפלה", "לפני", "הקדוש", "ברוך", "הוא", "עד", "שאחזתו", "אחילו", "מאי", "אחילו", "אמר", "רבי", "אלעזר", "אש", "של", "עצמות", "מאי", "אש", "של", "עצמות", "אמר", "אביי", "אשתא", "דגרמי"]

abbrev continued (seized : Bool) := !seized

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 1).take 1 = ["משה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["אליעזר", "הגדול"]) else
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase (q a : Nat) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 2 = ["מאי", "אחילו"] ∧
     (words.drop 29).take 4 = ["מאי", "אש", "של", "עצמות"]) ∧
    (q = 2 → a = q → q + a = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «moses» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 3 = ["עד", "שאחזתו", "אחילו"]) ∧
    (continued s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MosesPrayerFever
