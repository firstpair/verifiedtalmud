import VerifiedTalmud.Catalog
/-! 134a:13–14. The first flag says the favor is given in judgment, the second that it is given from one’s own property. Judgment may not favor the poor, as the verse forbids it. Give him justice from your own: in a doubtful case, give from your own property. -/
namespace Talmud.JusticeFromYourOwn
open Catalog

def paragraph13 : List String := ["אמר", "לו", "אל", "תשנה", "אותה", "אלא", "בלשון", "בן", "תדל", "והא", "טעמא", "קאמר", "דאמר", "ר\"ש", "בן", "לקיש", "מאי", "דכתיב", "(תהלים", "פב,", "ג)", "עני", "ורש", "הצדיקו", "מאי", "הצדיקו"]
def paragraph14 : List String := ["אילימא", "בדינים", "והא", "כתיב", "(שמות", "כג,", "ג)", "ודל", "לא", "תהדר", "בריבו", "אלא", "צדק", "משלך", "ותן", "לו"]

def words : List String := paragraph13 ++ paragraph14
abbrev favorPoor (inJudgment fromOwn : Bool) : Bool := !inJudgment && fromOwn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 14).take 2 = ["בן", "לקיש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 4 = ["ודל", "לא", "תהדר", "בריבו"]) ∧
    (favorPoor true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 38).take 4 = ["צדק", "משלך", "ותן", "לו"]) ∧
    (favorPoor false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JusticeFromYourOwn
