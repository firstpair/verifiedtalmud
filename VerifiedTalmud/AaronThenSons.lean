import VerifiedTalmud.Catalog
/-! 5b:8–9. The first flag marks the tunic and mitre. The second selects the view “Aaron and afterwards his sons” for the sash. For the sash only the chosen view matters. -/
namespace Talmud.AaronThenSons
open Catalog

def paragraph8 : List String := ["אלא", "כיצד", "הלבישן", "למיסבר", "קראי", "פליגי", "בה", "בני", "ר'", "חייא", "ורבי", "יוחנן", "חד", "אמר", "אהרן", "ואח\"כ", "בניו", "וחד", "אמר", "אהרן", "ובניו", "בבת", "אחת"]
def paragraph9 : List String := ["אמר", "אביי", "בכתונת", "ומצנפת", "כולי", "עלמא", "לא", "פליגי", "דאהרן", "ואח\"כ", "בניו", "דבין", "בצוואה", "ובין", "בעשיה", "אהרן", "קדים", "כי", "פליגי", "באבנט", "מאן", "דאמר", "אהרן", "ואחר", "כך", "בניו", "דכתיב", "(ויקרא", "ח,", "ז)", "ויחגור", "אותו", "באבנט", "והדר", "כתיב", "ויחגור", "אותם", "אבנט", "ומאן", "דאמר", "אהרן", "ובניו", "בבת", "אחת", "דכתיב", "(שמות", "כט,", "ט)", "וחגרת", "אותם", "ולמאן", "דאמר", "אהרן", "ובניו", "בבת", "אחת", "הכתיב", "ויחגור", "אותו", "באבנט", "והדר", "כתיב", "ויחגור", "אותם", "אבנט"]

def words : List String := paragraph8 ++ paragraph9
abbrev aaronFirst (tunicOrMitre firstView : Bool) := tunicOrMitre || firstView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["אביי"]) else
  if p = «aaron» then decide ((words.drop 14).take 1 = ["אהרן"]) else
  false

theorem textualCase (t v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 25).take 9 = ["בכתונת", "ומצנפת", "כולי", "עלמא", "לא", "פליגי", "דאהרן", "ואח\"כ", "בניו"]) ∧
    (aaronFirst t v = true ↔ t = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 12).take 11 = ["חד", "אמר", "אהרן", "ואח\"כ", "בניו", "וחד", "אמר", "אהרן", "ובניו", "בבת", "אחת"]) ∧
    (aaronFirst false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AaronThenSons
