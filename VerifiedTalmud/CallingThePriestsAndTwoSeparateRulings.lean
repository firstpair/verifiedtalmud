import VerifiedTalmud.Catalog
/-! 38b:1. Use the aligned explanation of Abaye’s rule. Many means at least two, otherwise exactly one. The second name records the view declined. Assume an otherwise eligible leader. -/
namespace Talmud.CallingThePriestsAndTwoSeparateRulings
open Catalog

def words : List String := ["משלהם", "תהא", "והילכתא", "כוותיה", "דאביי", "ולית", "הילכתא", "כוותיה", "דרב", "חסדא:"]

abbrev accepted := («abaye»,«rav-chisda»)
abbrev calls (many _priestLeader : Bool) := many

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 1 = ["דאביי"]) else
  if p = «rav-chisda» then decide ((words.drop 8).take 2 = ["דרב", "חסדא:"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 3 = ["והילכתא", "כוותיה", "דאביי"]) ∧
    (accepted.1 = «abaye» ∧ calls false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 0).take 2 = ["משלהם", "תהא"] ∧
     (words.drop 5).take 5 = ["ולית", "הילכתא", "כוותיה", "דרב", "חסדא:"]) ∧
    (accepted.2 = «rav-chisda» ∧ calls m true = calls m false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CallingThePriestsAndTwoSeparateRulings
