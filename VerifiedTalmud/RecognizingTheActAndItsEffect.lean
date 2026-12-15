import VerifiedTalmud.Catalog
/-! 85b:3–4. For the living nine-month offspring distinguish recognition of the act from the absence of an independent requirement. The objection invokes a separate obligation even in the ordinary case. -/
namespace Talmud.RecognizingTheActAndItsEffect
open Catalog

def paragraph3 : List String := ["לא", "צריכא", "לשוחט", "את", "הטרפה", "ומצא", "בה", "בן", "ט'", "חי", "סד\"א", "הואיל", "דאמר", "רבי", "מאיר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "תהני", "ליה", "שחיטת", "אמו", "ולא", "ליבעי", "שחיטה", "קמשמע", "לן"]
def paragraph4 : List String := ["ותסברא", "והאמר", "ר\"מ", "בן", "פקועה", "טעון", "שחיטה"]

def words : List String := paragraph3 ++ paragraph4
abbrev coversOffspring (recognized separateDuty : Bool) := recognized && !separateDuty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 5 = ["שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"] ∧
     (words.drop 20).take 7 = ["תהני", "ליה", "שחיטת", "אמו", "ולא", "ליבעי", "שחיטה"]) ∧
    (coversOffspring true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 6 = ["והאמר", "ר\"מ", "בן", "פקועה", "טעון", "שחיטה"]) ∧
    (coversOffspring r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RecognizingTheActAndItsEffect
