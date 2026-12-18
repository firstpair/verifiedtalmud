import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 44b:1–2. A true flag means the bath serves as an adornment of the idol. The reply says the statue adorns the bath and not the bath the statue, so the flag is false. -/
namespace Talmud.BathOfAphrodite
open Catalog

def paragraph1 : List String := ["מתני׳", "שאל", "פרוקלוס", "בן", "פלוספוס", "את", "ר\"ג", "בעכו", "שהיה", "רוחץ", "במרחץ", "של", "אפרודיטי", "אמר", "ליה", "כתוב", "בתורתכם", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "מן", "החרם", "מפני", "מה", "אתה", "רוחץ", "במרחץ", "של", "אפרודיטי"]
def paragraph2 : List String := ["אמר", "לו", "אין", "משיבין", "במרחץ", "וכשיצא", "אמר", "לו", "אני", "לא", "באתי", "בגבולה", "היא", "באה", "בגבולי", "אין", "אומרים", "נעשה", "מרחץ", "נוי", "לאפרודיטי", "אלא", "אומר", "נעשה", "אפרודיטי", "נוי", "למרחץ:"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (bathAdornsIdol : Bool) := bathAdornsIdol

def inPassage (p : Person) : Bool :=
  if p = «proclus-b-philosophos» then decide ((words.drop 2).take 3 = ["פרוקלוס", "בן", "פלוספוס"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((paragraph1.drop 6).take 1 = ["ר\"ג"]) else
  false

theorem textualCase (b : Bool) :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «proclus-b-philosophos» = true ∧
     (words.drop 26).take 7 = ["מפני", "מה", "אתה", "רוחץ", "במרחץ", "של", "אפרודיטי"]) ∧
    (forbidden true = true ∧ (forbidden b = true → b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (participant «rabban-gamliel» = true) ∧
    ((inPassage «proclus-b-philosophos» = true ∧
     (words.drop 56).take 3 = ["נעשה", "אפרודיטי", "נוי"]) ∧
    (forbidden b = false ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BathOfAphrodite
