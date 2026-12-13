import VerifiedTalmud.Catalog
/-! 83b:11. Within Rabbi Shimon’s comparison, when one item is brought on its own and the other on account of it, their outcomes differ even when their fitness coincides. Under the stated comparison, switching the fitness of the sacrifice and its accompanying libations cannot reverse which item stays. -/
namespace Talmud.ShimonAndTheDependentLibations
open Catalog

def words : List String := ["רבי", "שמעון", "אומר", "הזבח", "כשר", "כו':", "תניא", "רבי", "שמעון", "אומר", "עולה", "מה", "עולה", "הבאה", "בגלל", "עצמה", "אף", "כל", "הבאין", "בגלל", "עצמן", "יצאו", "נסכים", "הבאין", "בגלל", "זבח"]

def stays (independent _fit : Bool) := independent

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 10 = ["מה", "עולה", "הבאה", "בגלל", "עצמה", "אף", "כל", "הבאין", "בגלל", "עצמן"]) ∧
    (stays true f ≠ stays false f ∧ stays true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 21).take 5 = ["יצאו", "נסכים", "הבאין", "בגלל", "זבח"]) ∧
    ((stays true a, stays false b) = (stays true b, stays false a) ∧ stays false b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShimonAndTheDependentLibations
