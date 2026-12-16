import VerifiedTalmud.Catalog
/-! 100a:11. Assume the proposed reading of an error in an explicit Mishnah. A change before issuance is not a reversal. Rav Safra reports a change before the decision was issued. This is the suggested reconstruction of the disagreement. -/
namespace Talmud.BeforeOrAfterIssuingTheDecision
open Catalog

def words : List String := ["לימא", "בהא", "קמיפלגי", "מר", "סבר", "טעה", "בדבר", "משנה", "חוזר", "ומר", "סבר", "אינו", "חוזר"]

abbrev reverse669 (dimi issued error : Bool) := dimi && issued && error

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 2 = ["מר", "סבר"]) else
  if p = «rav-safra» then decide ((words.drop 9).take 2 = ["ומר", "סבר"]) else
  false

theorem textualCase (i e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 9 = ["לימא", "בהא", "קמיפלגי", "מר", "סבר", "טעה", "בדבר", "משנה", "חוזר"]) ∧
    (reverse669 true i e = true ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

theorem consequence (i e : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 9).take 4 = ["ומר", "סבר", "אינו", "חוזר"]) ∧
    (reverse669 true i e ≠ reverse669 false i e ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.BeforeOrAfterIssuingTheDecision
