import VerifiedTalmud.Catalog
/-! 75b:9. Two, fire and water (Psalms 66:12). Flags: through fire; through water. The debtor is brought through both. -/
namespace Talmud.LenderWhoTroublesTheBorrower
open Catalog

def words : List String := ["ר'", "אמי", "ורבי", "אסי", "דאמרי", "תרוייהו", "כאילו", "דנו", "בשני", "דינין", "שנאמר", "(תהלים", "סו,", "יב)", "הרכבת", "אנוש", "לראשנו", "באנו", "באש", "ובמים"]

abbrev punishments : Nat := 2
abbrev throughBoth (fire water : Bool) : Bool := fire && water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 2).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 6).take 4 = ["כאילו", "דנו", "בשני", "דינין"]) ∧
    (punishments = 2 ∧ (k + 1 = punishments → k = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold punishments
  omega

theorem consequence (f w : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 17).take 3 = ["באנו", "באש", "ובמים"]) ∧
    (throughBoth true true = true ∧ throughBoth f false = false ∧ throughBoth false w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.LenderWhoTroublesTheBorrower
