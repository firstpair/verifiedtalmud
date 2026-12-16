import VerifiedTalmud.Catalog
/-! 47b:15. Assume immersion and emergence complete the conversion. Record apostasy separately from the effect of an otherwise valid act of betrothal. Holding the act fixed, reversion changes the description of the person while leaving the effect of betrothal unchanged. -/
namespace Talmud.ConversionAndSubsequentBetrothal
open Catalog

def words : List String := ["טבל", "ועלה", "הרי", "הוא", "כישראל", "לכל", "דבריו:", "למאי", "הלכתא", "דאי", "הדר", "ביה", "ומקדש", "בת", "ישראל", "ישראל", "מומר", "קרינא", "ביה", "וקידושיו", "קידושין:"]

abbrev after159 (reverts validAct : Bool) := (reverts,validAct)

theorem textualCase (r : Bool) :
    ((words.drop 0).take 7 = ["טבל", "ועלה", "הרי", "הוא", "כישראל", "לכל", "דבריו:"] ∧
     (words.drop 9).take 6 = ["דאי", "הדר", "ביה", "ומקדש", "בת", "ישראל"]) ∧
    ((after159 r true).1 = r ∧ (after159 r true).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 6 = ["ישראל", "מומר", "קרינא", "ביה", "וקידושיו", "קידושין:"]) ∧
    ((after159 true a).1 ≠ (after159 false a).1 ∧ (after159 true a).2 = (after159 false a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ConversionAndSubsequentBetrothal
