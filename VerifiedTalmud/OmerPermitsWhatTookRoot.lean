import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71a:1–3. The flag says he has already explained the source in the mishna for the omer permitting grain that took root. He was told not to sit on his legs until he explained it. The first flag says the grain took root before the omer, the second that it was already aviv. “Aviv” implies grain that is not aviv, which is grain that has taken root though it has not reached a third of its growth. -/
namespace Talmud.OmerPermitsWhatTookRoot
open Catalog

def paragraph1 : List String := ["לרבי", "יאשיה", "דדריה", "לא", "תיתב", "אכרעיך", "עד", "דמפרשת", "ליה", "להא", "מתניתין", "מנין", "לעומר", "שמתיר", "בהשרשה"]
def paragraph2 : List String := ["מנלן", "דכתיב", "(ויקרא", "ב,", "יד)", "אביב", "לאו", "מכלל", "דאיכא", "דלאו", "אביב"]
def paragraph3 : List String := ["דלאו", "אביב", "ולעולם", "דעייל", "שליש"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev permittedByOmer (rootedBefore : Bool) (aviv : Bool) : Bool := rootedBefore || aviv
abbrev asked (p : Person) (explained : Bool) : Bool := decide (p = «rabbi-yoshiya-of-his-generation») && !explained

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiya-of-his-generation» then decide ((words.drop 1).take 2 = ["יאשיה", "דדריה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yoshiya-of-his-generation» = true ∧
     (words.drop 0).take 8 = ["לרבי", "יאשיה", "דדריה", "לא", "תיתב", "אכרעיך", "עד", "דמפרשת"]) ∧
    (asked «rabbi-yoshiya-of-his-generation» b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yoshiya-of-his-generation» = true ∧
     (words.drop 26).take 5 = ["דלאו", "אביב", "ולעולם", "דעייל", "שליש"]) ∧
    (permittedByOmer a b = true ↔ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OmerPermitsWhatTookRoot
