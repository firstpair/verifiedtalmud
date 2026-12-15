import VerifiedTalmud.Catalog
/-! 5b:4. For the transgressor under discussion the burnt offering is presented as a gift. Model the hypothetical narrow reading. The reverse hypothesis leaves the obligatory sin offering outside a voluntary-only rule. Both clauses are needed within these alternatives. -/
namespace Talmud.TwoSourcesForTheExcludedOfferings
open Catalog

def words : List String := ["חדא", "בחטאת", "וחדא", "בעולה", "וצריכי", "דאי", "אשמעינן", "חטאת", "משום", "דלכפרה", "הוא", "אבל", "עולה", "דדורון", "הוא", "אימא", "לקבל", "מיניה", "ואי", "אשמעינן", "עולה", "משום", "דלאו", "חיובא", "הוא", "אבל", "חטאת", "דחיובא", "הוא", "אימא", "לקבל", "מיניה", "צריכא"]

inductive Offering where | sin | burnt deriving DecidableEq
open Offering
abbrev excludes (atonement voluntary : Bool) (o : Offering) := if o = sin then atonement else voluntary

theorem textualCase  :
    ((words.drop 5).take 13 = ["דאי", "אשמעינן", "חטאת", "משום", "דלכפרה", "הוא", "אבל", "עולה", "דדורון", "הוא", "אימא", "לקבל", "מיניה"]) ∧
    (excludes true false sin = true ∧ excludes true false burnt = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a v : Bool) :
    ((words.drop 18).take 15 = ["ואי", "אשמעינן", "עולה", "משום", "דלאו", "חיובא", "הוא", "אבל", "חטאת", "דחיובא", "הוא", "אימא", "לקבל", "מיניה", "צריכא"]) ∧
    ((excludes a v sin && excludes a v burnt) = true ↔ a = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases v <;> decide

end Talmud.TwoSourcesForTheExcludedOfferings
