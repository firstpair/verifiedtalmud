import VerifiedTalmud.Catalog
/-! 50a:3. The answer interprets Rabbi Akiva’s designation as priority in the sequence of payment cases. Hold liability fixed and vary textual position. The pair below realizes a first and a later case with payment in both. This witnesses the logical difference between selection and exclusivity. -/
namespace Talmud.PriorityRatherThanExclusivityInThePitClause
open Catalog

def words : List String := ["אלא", "מאי", "זהו", "בור", "האמור", "בתורה", "דקאמר", "ר\"ע", "זהו", "בור", "שפתח", "בו", "הכתוב", "תחלה", "לתשלומין"]

abbrev priority110 (first liable : Bool) := first && liable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 6 = ["זהו", "בור", "האמור", "בתורה", "דקאמר", "ר\"ע"] ∧
     (words.drop 8).take 7 = ["זהו", "בור", "שפתח", "בו", "הכתוב", "תחלה", "לתשלומין"]) ∧
    (priority110 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 5 = ["שפתח", "בו", "הכתוב", "תחלה", "לתשלומין"]) ∧
    (∃ a b : Bool, a = true ∧ b = true ∧ priority110 true a = true ∧ priority110 false b = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true, true, by decide⟩

end Talmud.PriorityRatherThanExclusivityInThePitClause
