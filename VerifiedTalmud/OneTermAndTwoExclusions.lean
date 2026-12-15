import VerifiedTalmud.Catalog
/-! 29b:14. Follow the aligned explanation of the two identically spelled forms. Wife denotes the particular marital case in this dispute. Assume a single use of the term for this question. Leave the request for another source unanswered. -/
namespace Talmud.OneTermAndTwoExclusions
open Catalog

def words : List String := ["ולוי", "נמי", "והכתיב", "זונה", "אמר", "לך", "ההיא", "זונה", "ולא", "זונה", "ורב", "ההיא", "זונה", "ולא", "זונה", "מנא", "לי'"]

inductive Exclusion where | wife | maleRecipient deriving DecidableEq
abbrev useOfTerm (levi : Bool) := if levi then Exclusion.maleRecipient else Exclusion.wife

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 1 = ["ולוי"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["ורב"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["ולוי", "נמי", "והכתיב", "זונה"] ∧
     (words.drop 6).take 4 = ["ההיא", "זונה", "ולא", "זונה"]) ∧
    (useOfTerm l = .maleRecipient ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Exclusion) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 7 = ["ורב", "ההיא", "זונה", "ולא", "זונה", "מנא", "לי'"]) ∧
    (useOfTerm false ≠ e ↔ e = .maleRecipient) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneTermAndTwoExclusions
