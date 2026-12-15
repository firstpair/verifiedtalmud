import VerifiedTalmud.Catalog
/-! 24a:24–26. The flags mark a disqualified offering and a firstborn. His view that sanctity is retained covers disqualified offerings but perhaps not the firstborn. The flag marks a firstborn. They are sold in the market and weighed, for the gain of the Temple; a firstborn is not, so the view keeps the distinction. -/
namespace Talmud.TheFirstbornAndElazarSonOfShimon
open Catalog

def paragraph24 : List String := ["ולוקמא", "אידי", "ואידי", "כר\"א", "בר\"ש"]
def paragraph25 : List String := ["דלמא", "כי", "אמר", "ר\"א", "ברבי", "שמעון", "בפסולי", "[מוקדשין]", "דאלימי", "למיתפס", "פדיונן", "אבל", "בבכור", "לא"]
def paragraph26 : List String := ["ור\"א", "בר\"ש", "לית", "ליה", "הא", "דתנן", "כל", "פסולי", "המוקדשין", "נשחטין", "באיטליז", "ונמכרין", "באיטליז", "ונשקלין", "בליטרא", "אלמא", "כיון", "דשרית", "ליה", "טפי", "וזבין"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26
abbrev retained (disqualified firstborn : Bool) : Bool := disqualified && !firstborn

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 8).take 3 = ["ר\"א", "ברבי", "שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 5 = ["ולוקמא", "אידי", "ואידי", "כר\"א", "בר\"ש"]) ∧
    (retained true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 30).take 4 = ["ונמכרין", "באיטליז", "ונשקלין", "בליטרא"]) ∧
    (retained false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheFirstbornAndElazarSonOfShimon
