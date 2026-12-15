import VerifiedTalmud.Catalog
/-! 22a:11. The first flag says the creature began in water, the second that it fills the measure alone. Gnats begin in water, so even alone they count for immersion. The baraita is Rabban Shimon ben Gamliel’s (רשב״ג), left unnamed because it does not settle which. The first flag says the source began in water, the second that it is water itself. One may immerse in the fluid of a fish’s eye, since a fish began in water. -/
namespace Talmud.ImmersingInAFishEye
open Catalog

def words : List String := ["אלא", "למעוטי", "יבחושין", "אדומין", "אפילו", "בעינייהו", "נמי", "דהא", "תניא", "רשב\"ג", "אומר", "כל", "שתחילת", "ברייתו", "מן", "המים", "מטבילין", "בו", "ואמר", "רב", "יצחק", "בר", "אבדימי", "מטבילין", "בעינו", "של", "דג"]

abbrev excludedGnats (originWater alone : Bool) : Bool := !originWater && alone
abbrev immerseIn (originWater isWater : Bool) : Bool := originWater || isWater

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 19).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 0).take 7 = ["אלא", "למעוטי", "יבחושין", "אדומין", "אפילו", "בעינייהו", "נמי"]) ∧
    (excludedGnats true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 23).take 4 = ["מטבילין", "בעינו", "של", "דג"]) ∧
    (immerseIn true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ImmersingInAFishEye
