import VerifiedTalmud.Catalog
/-! 53b:3. The comparison concerns three offerings already counted as most sacred. Leviticus 6:10 supplies the comparison with sin and guilt offerings in the aligned explanation. Combine the explicit scriptural comparison and the additional clarification. The model tests how the classification is conveyed within this set. -/
namespace Talmud.WhyStateTheRankOfTheBurntOffering
open Catalog

def words : List String := ["גמ׳", "עולה", "מ\"ט", "תני", "ליה", "קדשי", "קדשים", "משום", "דלא", "כתיב", "בה", "(לה')", "קדשי", "קדשים", "היא:"]

inductive Offering1770 where | burnt | sin | guilt deriving DecidableEq
abbrev explicit1770 (o : Offering1770) := decide (o ≠ .burnt)
abbrev supplied1770 (o : Offering1770) := !explicit1770 o

theorem textualCase (o : Offering1770) :
    ((words.drop 1).take 6 = ["עולה", "מ\"ט", "תני", "ליה", "קדשי", "קדשים"] ∧
     (words.drop 7).take 4 = ["משום", "דלא", "כתיב", "בה"]) ∧
    (supplied1770 o = true ↔ o = .burnt) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Offering1770) :
    ((words.drop 7).take 4 = ["משום", "דלא", "כתיב", "בה"] ∧
     (words.drop 12).take 3 = ["קדשי", "קדשים", "היא:"]) ∧
    ((explicit1770 o || supplied1770 o) = true ∧ (explicit1770 o && supplied1770 o) = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhyStateTheRankOfTheBurntOffering
