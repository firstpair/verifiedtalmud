import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 18a:5–6. “Wash your heart from wickedness” is read of a sentence that repentance can still tear up. The first flag marks repentance, the second a sentence sealed with an oath. The answer: both verses speak after the sentence; one speaks of a sentence accompanied by an oath, which is not torn up, the other of a sentence without an oath, which is. -/
namespace Talmud.SentenceWithAnOath
open Catalog

def paragraph5 : List String := ["וגזר", "דין", "דצבור", "מי", "מיקרע", "והא", "כתוב", "אחד", "אומר", "(ירמיהו", "ד,", "יד)", "כבסי", "מרעה", "לבך", "וכתיב", "(ירמיהו", "ב,", "כב)", "כי", "אם", "תכבסי", "בנתר", "ותרבי", "לך", "בורית", "נכתם", "עונך", "לפני", "מאי", "לאו", "כאן", "קודם", "גזר", "דין", "כאן", "לאחר", "גזר", "דין"]
def paragraph6 : List String := ["לא", "אידי", "ואידי", "לאחר", "גזר", "דין", "ולא", "קשיא", "כאן", "בגזר", "דין", "שיש", "עמו", "שבועה", "כאן", "בגזר", "דין", "שאין", "עמו", "שבועה"]

def words : List String := paragraph5 ++ paragraph6
abbrev canBeTorn (repented withOath : Bool) : Bool := repented && !withOath


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph5.drop 9).take 3 = ["(ירמיהו", "ד,", "יד)"]) else
  false

theorem textualCase  :
    (participant «jeremiah» = true) ∧
    (((words.drop 12).take 3 = ["כבסי", "מרעה", "לבך"]) ∧
    (canBeTorn true false = true ∧ canBeTorn false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «jeremiah» = true) ∧
    (((words.drop 47).take 6 = ["כאן", "בגזר", "דין", "שיש", "עמו", "שבועה"]) ∧
    (canBeTorn true true = false ∧ canBeTorn true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SentenceWithAnOath
