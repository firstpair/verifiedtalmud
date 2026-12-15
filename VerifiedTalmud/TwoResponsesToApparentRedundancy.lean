import VerifiedTalmud.Catalog
/-! 13b:15–16. His response concerns the transmitted wording of the mishna. The proposal of assistance by a friend is part of the question. The separate discussion retains the illness-related case by distinguishing its cause. Only the first answer is attributed to Yose. -/
namespace Talmud.TwoResponsesToApparentRedundancy
open Catalog

def paragraph15 : List String := ["הסומא", "איהי", "תבדוק", "לנפשה", "ותיחזי", "לחבירתה", "א\"ר", "יוסי", "ברבי", "חנינא", "סומא", "אינה", "משנה"]
def paragraph16 : List String := ["ושנטרפה", "דעתה", "היינו", "שוטה", "שנטרפה", "דעתה", "מחמת", "חולי"]

def words : List String := paragraph15 ++ paragraph16
inductive Response where | omit | distinguish deriving DecidableEq
abbrev treatment (illness : Bool) := if illness then Response.distinguish else Response.omit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 10).take 3 = ["סומא", "אינה", "משנה"]) ∧
    (treatment false = .omit) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 15).take 2 = ["היינו", "שוטה"] ∧
     (words.drop 17).take 4 = ["שנטרפה", "דעתה", "מחמת", "חולי"]) ∧
    (treatment i = .distinguish ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoResponsesToApparentRedundancy
