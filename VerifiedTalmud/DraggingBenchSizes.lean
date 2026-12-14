import VerifiedTalmud.Catalog
/-! 29b:8–9. A true flag denotes large furniture. Ulla says everyone permits large items and the dispute concerns small ones. The other reading limits the permission to large items. Rav Yosef cites a teaching that lists a bed, a chair and a bench together, modeled as permitting both sizes. -/
namespace Talmud.DraggingBenchSizes
open Catalog

def paragraph8 : List String := ["ריש", "כנישתא", "דבצרה", "גרר", "ספסלא", "לעילא", "מר'", "ירמיה", "רבה", "א\"ל", "כמאן", "כר\"ש", "אימר", "דאמר", "ר\"ש", "בגדולים", "דלא", "אפשר", "בקטנים", "מי", "אמר", "ופליגא", "דעולא", "דאמר", "עולא", "מחלוקת", "בקטנים", "אבל", "בגדולים", "ד\"ה", "מותר"]
def paragraph9 : List String := ["מתיב", "רב", "יוסף", "ר\"ש", "אומר", "גורר", "אדם", "מטה", "כסא", "וספסל", "ובלבד", "שלא", "יתכוין", "לעשות", "חריץ", "קתני", "גדולים", "וקתני", "קטנים", "קשיא", "לתרווייהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev ullaDispute (large : Bool) := !large
abbrev yirmeyaPermit (large : Bool) := large
abbrev baraita (_large : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 22).take 1 = ["דעולא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 3 = ["מתיב", "רב", "יוסף"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 4 = ["מחלוקת", "בקטנים", "אבל", "בגדולים"]) ∧
    (ullaDispute l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 46).take 6 = ["קתני", "גדולים", "וקתני", "קטנים", "קשיא", "לתרווייהו"]) ∧
    (yirmeyaPermit l ≠ baraita l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DraggingBenchSizes
