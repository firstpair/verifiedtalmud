import VerifiedTalmud.Catalog
/-! 42a:9. Before the additional exclusion, the hypothetical reading distinguishes a forewarned ox from an ordinary ox. Compare the proposed distinction with excluding oxen altogether, holding other premises fixed. -/
namespace Talmud.AbayeEmbarrassmentHypothesis
open Catalog

def words : List String := ["א\"ל", "אביי", "אלא", "מעתה", "גבי", "בושת", "נמי", "נימא", "הכי", "אנשים", "ולא", "שוורים", "הדומין", "לאנשים", "מה", "אנשים", "מועדין", "אף", "שוורים", "מועדין", "וקל", "וחומר", "לתמין", "דפטירי", "הדר", "כתב", "רחמנא", "בעל", "השור", "נקי", "תם", "פטור", "ומועד", "חייב"]

abbrev proposedLiability (warned exclusion : Bool) := warned && !exclusion

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["א\"ל", "אביי"] ∧
     (words.drop 30).take 4 = ["תם", "פטור", "ומועד", "חייב"]) ∧
    (proposedLiability w false = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["אנשים", "ולא", "שוורים", "הדומין", "לאנשים"]) ∧
    (proposedLiability w true ≠ proposedLiability w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AbayeEmbarrassmentHypothesis
