import VerifiedTalmud.Catalog
/-! 75b:11–12. The suggested observer might assume an unseen lease. If every lease would have become known, that explanation fails for someone who heard nothing. Varying the publicity premise matters only in that case. Even if a lease implies a report, the reverse implication needs a separate assumption. Both values of the lease proposition fit the implication when a report is heard. -/
namespace Talmud.ElazarAndThePublicityOfTheLease
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "אלעזר", "ונכרי", "הרי", "הוא", "כרבים", "מאי", "שנא", "ישראל", "דלא", "אסר", "דמאן", "דידע", "ידע", "ומאן", "דלא", "ידע", "סבר", "עירובי", "עירב", "נכרי", "נמי", "אמרינן", "דידע", "ידע", "דלא", "ידע", "סבר", "אגירי", "אוגר"]
def paragraph12 : List String := ["סתם", "נכרי", "אי", "איתא", "דאוגר", "מיפעא", "פעי"]

def words : List String := paragraph11 ++ paragraph12
def possible (announced heard : Bool) := !announced || heard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 5 = ["דלא", "ידע", "סבר", "עירובי", "עירב"] ∧
     (words.drop 26).take 5 = ["דלא", "ידע", "סבר", "אגירי", "אוגר"] ∧
     (words.drop 31).take 7 = ["סתם", "נכרי", "אי", "איתא", "דאוגר", "מיפעא", "פעי"]) ∧
    (possible true h ≠ possible false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 3 = ["דמאן", "דידע", "ידע"] ∧
     (words.drop 21).take 3 = ["נכרי", "נמי", "אמרינן"] ∧
     (words.drop 33).take 5 = ["אי", "איתא", "דאוגר", "מיפעא", "פעי"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ lease heard, possible lease heard = true → f heard = lease) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true rfl).symm.trans (h false true rfl); contradiction

end Talmud.ElazarAndThePublicityOfTheLease
