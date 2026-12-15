import VerifiedTalmud.Catalog
/-! 3b:1–2. Use the aligned example of a location invalid in the courtyard but acceptable at the private altar. Compare two proposed tests for descent after ascent. This is a comparison of hypothetical criteria. The question itself does not resolve the ruling. -/
namespace Talmud.ElazarsQuestionAfterEntryIntoTheCourtyard
open Catalog

def paragraph1 : List String := ["קלטוה", "מחיצות", "לכל", "דבר"]
def paragraph2 : List String := ["בעי", "ר\"א", "[עולת", "במת", "יחיד", "שהכניסה", "שנפסלה]", "עלו", "מהו", "שירדו"]

def words : List String := paragraph1 ++ paragraph2
abbrev questioner := «rabbi-elazar-b-pedat»
abbrev remove (entryControls invalidHere invalidThere : Bool) := if entryControls then invalidHere else invalidThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 4 = ["קלטוה", "מחיצות", "לכל", "דבר"] ∧
     (words.drop 4).take 2 = ["בעי", "ר\"א"] ∧
     (words.drop 11).take 3 = ["עלו", "מהו", "שירדו"]) ∧
    (questioner = «rabbi-elazar-b-pedat» ∧ remove true true false = true ∧ remove false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 3 = ["עלו", "מהו", "שירדו"]) ∧
    (remove true h t = remove false h t ↔ h = t) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.ElazarsQuestionAfterEntryIntoTheCourtyard
