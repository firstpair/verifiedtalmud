import VerifiedTalmud.Catalog
/-! 93b:10. The flag marks blood left on the finger after an earlier sprinkling. The supporting statement is cited by abbreviation and its author is not entered. -/
namespace Talmud.FingerResidueExcluded
open Catalog

def words : List String := ["מן", "הדם", "שבענין", "למעוטי", "מאי", "אמר", "רבא", "למעוטי", "שיריים", "שבאצבע", "מסייע", "לרבי", "אלעזר", "דאר\"א", "שיריים", "שבאצבע", "פסולין"]

abbrev valid (residue : Bool) := !residue

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 3 = ["למעוטי", "שיריים", "שבאצבע"]) ∧
    (valid r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 3 = ["שיריים", "שבאצבע", "פסולין"]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FingerResidueExcluded
