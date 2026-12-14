import VerifiedTalmud.Catalog
/-! 60a:6–9. Writing oral teaching was not permitted, but since it could not be kept otherwise, “it is a time to act for the Lord”. The flags mark the ban on writing and the lack of an alternative. Abaye asked; the answer was that one does not write it, simply because one does not write the Torah in parts, and “no alternative” does not override that here. -/
namespace Talmud.AggadaBookAndChildsScroll
open Catalog

def paragraph6 : List String := ["דר'", "יוחנן", "ור\"ש", "בן", "לקיש", "מעייני", "בספרא", "דאגדתא", "בשבתא", "והא", "לא", "ניתן", "ליכתב", "אלא", "כיון", "דלא", "אפשר", "(תהלים", "קיט,", "קכו)", "עת", "לעשות", "לה'", "הפרו", "תורתך", "ה\"נ", "כיון", "דלא", "אפשר", "עת", "לעשות", "לה'", "הפרו", "תורתך"]
def paragraph7 : List String := ["בעא", "מיניה", "אביי", "מרבה", "מהו", "לכתוב", "מגילה", "לתינוק", "להתלמד", "בה", "תיבעי", "למאן", "דאמר", "תורה", "מגילה", "מגילה", "ניתנה", "תיבעי", "למאן", "דאמר", "תורה", "חתומה", "ניתנה"]
def paragraph8 : List String := ["תיבעי", "למ\"ד", "תורה", "מגילה", "מגילה", "ניתנה", "כיון", "דמגילה", "מגילה", "ניתנה", "כותבין", "או", "דילמא", "כיון", "דאידבק", "אידבק"]
def paragraph9 : List String := ["תיבעי", "למ\"ד", "תורה", "חתומה", "ניתנה", "כיון", "דחתומה", "ניתנה", "אין", "כותבין", "או", "דילמא", "כיון", "דלא", "אפשר", "כתבינן", "א\"ל", "אין", "כותבין", "ומה", "טעם", "לפי", "שאין", "כותבין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev mayUse (forbiddenToWrite noAlternative : Bool) : Bool := !forbiddenToWrite || noAlternative
abbrev mayWriteChild (ruledNo noAlternative : Bool) : Bool := !ruledNo && noAlternative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["ור\"ש", "בן", "לקיש"]) else
  if p = «abaye» then decide ((words.drop 36).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 5 = ["עת", "לעשות", "לה'", "הפרו", "תורתך"]) ∧
    (mayUse true true = true ∧ mayUse true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 89).take 8 = ["א\"ל", "אין", "כותבין", "ומה", "טעם", "לפי", "שאין", "כותבין"]) ∧
    (mayWriteChild true n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AggadaBookAndChildsScroll
