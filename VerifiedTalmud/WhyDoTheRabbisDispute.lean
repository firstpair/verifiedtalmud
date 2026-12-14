import VerifiedTalmud.Catalog
/-! 26b:1. The Gemara tests the suggestion that the latter clause is Rabbi Akiva’s. A dispute fits only where agreement was not asserted. -/
namespace Talmud.WhyDoTheRabbisDispute
open Catalog

def words : List String := ["אלא", "סיפא", "דאמר", "לזה", "ולזה", "רבי", "עקיבא", "היא", "אמאי", "פליגי", "רבנן", "עליה", "והאמרת", "דברי", "הכל", "מותר"]

abbrev disputeExpected (allAgree : Bool) := !allAgree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 4 = ["והאמרת", "דברי", "הכל", "מותר"]) ∧
    (disputeExpected true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["אמאי", "פליגי", "רבנן", "עליה"]) ∧
    (disputeExpected a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhyDoTheRabbisDispute
