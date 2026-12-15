import VerifiedTalmud.Catalog
/-! 106b:6. Fix the proposed ordering of cases. The weaker example must itself carry a warning. Model only Avin’s proposed inference. Its extension requires the premise that warnings carry upward. -/
namespace Talmud.AvinsWarningInThePunishedCase
open Catalog

def words : List String := ["אלא", "אמר", "(ר'", "אבין)", "ק\"ו", "ומה", "במקום", "שלא", "ענש", "הזהיר", "מקום", "שענש", "אינו", "דין", "שהזהיר"]

abbrev carries (lessWarned monotoneRule : Bool) := lessWarned && monotoneRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 3).take 1 = ["אבין)"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 5).take 5 = ["ומה", "במקום", "שלא", "ענש", "הזהיר"]) ∧
    (carries w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 10).take 5 = ["מקום", "שענש", "אינו", "דין", "שהזהיר"]) ∧
    (carries true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AvinsWarningInThePunishedCase
