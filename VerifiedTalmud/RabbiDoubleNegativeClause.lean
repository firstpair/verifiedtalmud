import VerifiedTalmud.Catalog
/-! 32b:18. Read the two predicates in Rabbi’s quotation as propositional inputs. Negating the conjunction does not by itself identify which predicate holds. This is a logical independence test on the wording, without assuming that all valuations occur in practice. -/
namespace Talmud.RabbiDoubleNegativeClause
open Catalog

def words : List String := ["תניא", "כוותיה", "דאביי", "ורבא", "רבי", "אומר", "(במדבר", "ה,", "יט)", "אם", "לא", "שכב", "איש", "אותך", "ואם", "לא", "שטית", "וגו'"]

abbrev opening (source : Person) (first second : Bool) := decide (source = «rabi») && !first && !second

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["דאביי"]) else
  if p = «rava» then decide ((words.drop 3).take 1 = ["ורבא"]) else
  if p = «rabi» then decide ((words.drop 4).take 1 = ["רבי"]) else
  false

theorem textualCase (x y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 8 = ["אם", "לא", "שכב", "איש", "אותך", "ואם", "לא", "שטית"]) ∧
    (opening «rabi» x y = false ↔ x = true ∨ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (x y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["תניא", "כוותיה", "דאביי", "ורבא", "רבי", "אומר"]) ∧
    (opening «rabi» x y ≠ (!x) ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.RabbiDoubleNegativeClause
