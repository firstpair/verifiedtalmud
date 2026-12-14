import VerifiedTalmud.Catalog
/-! 47b:2. Model only whether this evidence establishes the holder’s claim to the field in the categories Rav Naḥman reports from Huna. Other possible grounds are outside the comparison. Fix the proof offered and vary only the exceptional status. -/
namespace Talmud.NahmanEvidenceException
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "לי", "הונא", "כולן", "שהביאו", "ראיה", "ראייתן", "ראיה", "ומעמידין", "שדה", "בידן", "גזלן", "שהביא", "ראיה", "אין", "ראייתו", "ראיה", "ואין", "מעמידין", "שדה", "בידו"]

abbrev established (evidence robber : Bool) := evidence && !robber

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  false

theorem textualCase (evidence robber : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 6).take 5 = ["כולן", "שהביאו", "ראיה", "ראייתן", "ראיה"] ∧
     (words.drop 14).take 6 = ["גזלן", "שהביא", "ראיה", "אין", "ראייתו", "ראיה"]) ∧
    (established evidence robber ≠ evidence ↔ evidence = true ∧ robber = true) := by
  refine ⟨by decide, ?_⟩
  cases evidence <;> cases robber <;> decide

theorem consequence (e a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 20).take 4 = ["ואין", "מעמידין", "שדה", "בידו"]) ∧
    (established e a ≠ established e b ↔ e = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> cases b <;> decide

end Talmud.NahmanEvidenceException
