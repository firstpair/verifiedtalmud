import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:16. The aligned explanation identifies Jochebed and Moses. Count months of pregnancy already elapsed at remarriage. A literal new beginning would require zero elapsed months. Yehuda bar Zevina compares pain at conception and birth. Assume the first was painless. This formalizes the homiletical reading and makes no general medical claim. -/
namespace Talmud.ConceptionAndBirthInZevinasReading
open Catalog

def words : List String := ["(שמות", "ב,", "ב)", "ותהר", "האשה", "ותלד", "בן", "והא", "הות", "מיעברא", "ביה", "תלתא", "ירחי", "מעיקרא", "א\"ר", "יהודה", "בר", "זבינא", "מקיש", "לידתה", "להורתה", "מה", "הורתה", "שלא", "בצער", "אף", "לידתה", "שלא", "בצער", "מכאן", "לנשים", "צדקניות", "שלא", "היו", "בפיתקה", "של", "חוה"]

abbrev prior1501 (elapsed : Nat) := elapsed = 3
abbrev comparison1501 (conception birth : Prop) := birth ↔ conception

def inPassage (p : Person) : Bool :=
  if p = «yokheved» then decide ((words.drop 4).take 1 = ["האשה"]) else
  if p = «moses» then decide ((words.drop 6).take 1 = ["בן"]) else
  if p = «rabbi-yehudah-b-zevina» then decide ((words.drop 15).take 3 = ["יהודה", "בר", "זבינא"]) else
  if p = «eve» then decide ((words.drop 36).take 1 = ["חוה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «yokheved» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-zevina» = true ∧
     inPassage «eve» = true ∧
     (words.drop 3).take 11 = ["ותהר", "האשה", "ותלד", "בן", "והא", "הות", "מיעברא", "ביה", "תלתא", "ירחי", "מעיקרא"]) ∧
    (prior1501 n → n ≠ 0 ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold prior1501
  omega

theorem consequence (c b : Prop) :
    (inPassage «yokheved» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-yehudah-b-zevina» = true ∧
     inPassage «eve» = true ∧
     (words.drop 18).take 11 = ["מקיש", "לידתה", "להורתה", "מה", "הורתה", "שלא", "בצער", "אף", "לידתה", "שלא", "בצער"] ∧
     (words.drop 32).take 5 = ["שלא", "היו", "בפיתקה", "של", "חוה"]) ∧
    (¬ c → (comparison1501 c b ↔ ¬b)) := by
  refine ⟨by decide, ?_⟩
  unfold comparison1501
  grind

end Talmud.ConceptionAndBirthInZevinasReading
