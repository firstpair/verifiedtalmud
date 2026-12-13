import VerifiedTalmud.Catalog
/-! 5b:12. Extract the paired predicates in Rav Ḥisda’s report. Consider only a contradicted denial of a loan or deposit. -/
namespace Talmud.DenialAsEvidence
open Catalog

def words : List String := ["תדע", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]

inductive Claim where | loan | deposit deriving DecidableEq
def pair (p : Person) (c : Claim) :=
  let i := if c = .loan then 10 else 13
  if p = «rav-chisda» then (words[i]?,words[i+1]?) else (none,none)
theorem clauses : pair «rav-chisda» .loan = (some "במלוה",some "כשר") ∧
    pair «rav-chisda» .deposit = (some "בפקדון",some "פסול") := by decide
theorem inverse (c : Claim) : (pair «rav-chisda» c).2 = some "פסול" ↔ c = .deposit := by
  cases c <;> decide
theorem distinguishes (a b : Claim) :
    (pair «rav-chisda» a).2 = (pair «rav-chisda» b).2 ↔ a = b := by
  cases a <;> cases b <;> decide

end Talmud.DenialAsEvidence
