import VerifiedTalmud.Catalog
/-! 31b:13–14. Represent the amount accepted to switch tasks by the wage less an agreed discount. The passage does not prescribe a fixed discount. Keep the discounts within wages and compare the differences in a common accounting unit. -/
namespace Talmud.AbayesValuationOfTimeAwayFromWork
open Catalog

def paragraph13 : List String := ["היה", "בטל", "מן", "הסלע", "לא", "יאמר", "לו", "תן", "לי", "סלע", "אלא", "נותן", "לו", "שכרו", "כפועל", "(בטל):", "(תנן)", "נותן", "לו", "שכרו", "כפועל", "בטל"]
def paragraph14 : List String := ["מאי", "כפועל", "בטל", "אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev speaker := «abaye»
abbrev substitute (wage discount : Nat) := wage - discount

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false

theorem textualCase (w d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 10 = ["היה", "בטל", "מן", "הסלע", "לא", "יאמר", "לו", "תן", "לי", "סלע"] ∧
     (words.drop 25).take 9 = ["אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה:"]) ∧
    (speaker = «abaye» ∧ (substitute w d < w ↔ w > 0 ∧ d > 0)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · unfold substitute
    omega

theorem consequence (w v d e : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 27).take 7 = ["כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה:"]) ∧
    (d ≤ w → e ≤ v → (substitute w d = substitute v e ↔ w + e = v + d)) := by
  refine ⟨by decide, ?_⟩
  unfold substitute
  omega

end Talmud.AbayesValuationOfTimeAwayFromWork
