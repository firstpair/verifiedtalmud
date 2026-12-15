import VerifiedTalmud.Catalog
/-! 15a:2. Abaye compares two conditions of a slave in the ox case. This is the statutory payment only. Test the objection to using different valuations to disprove a uniform rule. No actual market prices are assumed. -/
namespace Talmud.AbayesThirtySelaComparison
open Catalog

def words : List String := ["א\"ל", "אביי", "אי", "הכי", "גבי", "עבד", "נמי", "יאמרו", "עבד", "בריא", "שלשים", "עבד", "מוכה", "שחין", "שלשים"]

abbrev compensation (_healthy : Bool) : Nat := 30

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["עבד", "בריא", "שלשים", "עבד", "מוכה", "שחין", "שלשים"]) ∧
    (compensation h = compensation (!h)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 15 = ["א\"ל", "אביי", "אי", "הכי", "גבי", "עבד", "נמי", "יאמרו", "עבד", "בריא", "שלשים", "עבד", "מוכה", "שחין", "שלשים"]) ∧
    (a ≠ b → ¬ (a = compensation true ∧ b = compensation false)) := by
  refine ⟨by decide, ?_⟩
  unfold compensation; omega

end Talmud.AbayesThirtySelaComparison
