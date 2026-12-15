import VerifiedTalmud.Catalog
/-! 85b:10. Whether he fixed the price before measuring or measured before fixing the price. The flags mark a fixed price and completed measuring; with only one done, retraction is possible. Both of them, buyer and seller, may retract: the count is two. -/
namespace Talmud.PulledHisDonkeyDrivers
open Catalog

def words : List String := ["אמר", "רבא", "ת\"ש", "משך", "חמריו", "ופועליו", "והכניסן", "לתוך", "ביתו", "בין", "פסק", "עד", "שלא", "מדד", "ובין", "מדד", "עד", "שלא", "פסק", "שניהן", "יכולין", "לחזור", "בהן"]

abbrev canRetract (fixedPrice measured : Bool) : Bool := !(fixedPrice && measured)
abbrev retractors (buyer seller : Bool) : Nat := (if buyer then 1 else 0) + (if seller then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 9).take 10 = ["בין", "פסק", "עד", "שלא", "מדד", "ובין", "מדד", "עד", "שלא", "פסק"]) ∧
    (canRetract true false = true ∧ canRetract false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["שניהן", "יכולין", "לחזור", "בהן"]) ∧
    (retractors true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PulledHisDonkeyDrivers
