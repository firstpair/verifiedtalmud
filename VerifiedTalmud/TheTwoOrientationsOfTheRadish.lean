import VerifiedTalmud.Catalog
/-! 141a:5. The aligned explanation identifies the upper end as wide when the buried radish points downward. The other orientation brings the narrow end to the top. With the surrounding conditions fixed, reversal changes the result. -/
namespace Talmud.TheTwoOrientationsOfTheRadish
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "נחמן", "האי", "פוגלא", "מלמעלה", "למטה", "שרי", "מלמטה", "למעלה", "אסיר"]

inductive End where | wide | narrow deriving DecidableEq
abbrev topEnd (down : Bool) := if down then End.wide else End.narrow
abbrev removable (down : Bool) := decide (topEnd down = End.wide)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 5 = ["האי", "פוגלא", "מלמעלה", "למטה", "שרי"]) ∧
    (topEnd true = .wide ∧ removable true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 3 = ["מלמטה", "למעלה", "אסיר"]) ∧
    (removable false = false ∧ removable d ≠ removable (!d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheTwoOrientationsOfTheRadish
