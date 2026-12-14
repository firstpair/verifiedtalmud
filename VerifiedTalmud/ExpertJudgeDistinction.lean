import VerifiedTalmud.Catalog
/-! 33a:3. A true flag marks an expert judge, whose mistaken ruling is retracted on this proposal. The passage immediately challenges the proposal. This states the proposal only. The objection from the exemption of an expert follows in the same paragraph. -/
namespace Talmud.ExpertJudgeDistinction
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "במומחה", "כאן", "בשאינו", "מומחה", "ובמומחה", "מחזירין", "והקתני", "אם", "היה", "מומחה", "לב\"ד", "פטור", "מלשלם"]

abbrev retracted (expert : Bool) := expert

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 2).take 1 = ["יוסף"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 5 = ["כאן", "במומחה", "כאן", "בשאינו", "מומחה"]) ∧
    (retracted a ≠ retracted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 2 = ["ובמומחה", "מחזירין"]) ∧
    (retracted e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExpertJudgeDistinction
