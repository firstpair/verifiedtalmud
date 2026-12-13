import VerifiedTalmud.Catalog
/-! 126a:6. The two orientations of the animal across the threshold. -/
namespace Talmud.ThresholdOrientation
open Catalog

def words : List String := ["רבי", "אלעזר", "אומר", "פיו", "לפנים", "הבית", "טהור", "פיו", "לחוץ", "הבית", "טמא", "מפני", "שטומאה", "יוצאה", "דרך", "שוליו"]

def result (p : Person) (mouthInside : Bool) :=
  if p = «rabbi-elazar-b-pedat» then words[if mouthInside then 6 else 10]? else none
theorem orientation (m : Bool) : result «rabbi-elazar-b-pedat» m = some "טמא" ↔ m = false := by cases m <;> decide
theorem reversal (m : Bool) : result «rabbi-elazar-b-pedat» (!m) ≠ result «rabbi-elazar-b-pedat» m ∧
    words.drop 11 = ["מפני","שטומאה","יוצאה","דרך","שוליו"] := by cases m <;> decide

end Talmud.ThresholdOrientation
