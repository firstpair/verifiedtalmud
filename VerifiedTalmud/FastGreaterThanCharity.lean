import VerifiedTalmud.Catalog
/-! 32b:2–4. The first flag marks an act done with one’s body, the second one done with one’s money. A fast is performed with the body, charity with money. The first flag marks a priest, the second that he killed a person. A priest who killed may not lift his hands, since “your hands are full of blood”. -/
namespace Talmud.FastGreaterThanCharity
open Catalog

def paragraph2 : List String := ["וא\"ר", "אלעזר", "גדולה", "תענית", "יותר", "מן", "הצדקה", "מאי", "טעמא", "זה", "בגופו", "וזה", "בממונו:"]
def paragraph3 : List String := ["וא\"ר", "אלעזר", "גדולה", "תפלה", "יותר", "מן", "הקרבנות", "שנא'", "(ישעיהו", "א,", "יא)", "למה", "לי", "רוב", "זבחיכם", "וכתיב", "ובפרשכם", "כפיכם"]
def paragraph4 : List String := ["א\"ר", "יוחנן", "כל", "כהן", "שהרג", "את", "הנפש", "לא", "ישא", "את", "כפיו", "שנא'", "(ישעיהו", "א,", "טו)", "ידיכם", "דמים", "מלאו:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev outranks (withBody withMoney : Bool) : Bool := withBody && !withMoney
abbrev mayLiftHands (priest killed : Bool) : Bool := priest && !killed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["וא\"ר", "אלעזר", "גדולה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 4 = ["א\"ר", "יוחנן", "כל", "כהן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["גדולה", "תענית", "יותר", "מן", "הצדקה"]) ∧
    (outranks true false = true ∧ outranks false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 9 = ["כל", "כהן", "שהרג", "את", "הנפש", "לא", "ישא", "את", "כפיו"]) ∧
    (mayLiftHands true true = false ∧ mayLiftHands p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FastGreaterThanCharity
