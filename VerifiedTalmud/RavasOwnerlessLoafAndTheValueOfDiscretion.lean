import VerifiedTalmud.Catalog
/-! 34b:1. Hold consecration and taking for food fixed. Compare two possible benefit assessments. Use the same currency for the loaf and discretionary benefit. Assume no fixed discount. -/
namespace Talmud.RavasOwnerlessLoafAndTheValueOfDiscretion
open Catalog

def words : List String := ["אמר", "רבא", "היתה", "לפניו", "ככר", "של", "הפקר", "ואמר", "ככר", "זו", "הקדש", "נטלה", "לאוכלה", "מעל", "לפי", "כולה", "להורישה", "לבניו", "מעל", "לפי", "טובת", "הנאה", "שבה"]

abbrev charge (eat : Bool) (whole benefit : Nat) := if eat then whole else benefit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (w a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["אמר", "רבא", "היתה", "לפניו", "ככר", "של", "הפקר"] ∧
     (words.drop 11).take 5 = ["נטלה", "לאוכלה", "מעל", "לפי", "כולה"]) ∧
    (charge true w a = w ∧ charge true w a = charge true w b) := by
  refine ⟨by decide, ?_⟩
  simp [charge]

theorem consequence (w b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 7 = ["להורישה", "לבניו", "מעל", "לפי", "טובת", "הנאה", "שבה"]) ∧
    (charge false w b < charge true w b ↔ b < w) := by
  refine ⟨by decide, ?_⟩
  simp [charge]

end Talmud.RavasOwnerlessLoafAndTheValueOfDiscretion
