import VerifiedTalmud.Catalog
/-! 84a:11–14. The first flag marks blood the verse says is poured out like water, the second the blood of an undomesticated animal or bird. Domestic blood is poured like water, and water is not covered. The first flag marks real water, the second a liquid the verse calls water; the number counts exclusions in the verse on immersion. Two exclusions are written, one for other liquids and one for blood, so blood does not purify. -/
namespace Talmud.BloodPouredLikeWaterNotForImmersion
open Catalog

def paragraph11 : List String := ["אמר", "ליה", "עליך", "אמר", "קרא", "(דברים", "יב,", "טז)", "על", "הארץ", "תשפכנו", "כמים", "מה", "מים", "לא", "בעי", "כסוי", "אף", "האי", "נמי", "לא", "בעי", "כסוי"]
def paragraph12 : List String := ["אלא", "מעתה", "יטבילו", "בו", "אמר", "קרא", "(ויקרא", "יא,", "לו)", "אך", "מעין", "ובור", "מקוה", "מים", "יהיה", "טהור", "הני", "אין", "מידי", "אחרינא", "לא"]
def paragraph13 : List String := ["ואימא", "ה\"מ", "למעוטי", "שאר", "משקין", "דלא", "איקרו", "מים", "אבל", "דם", "דאיקרי", "מים", "ה\"נ"]
def paragraph14 : List String := ["תרי", "מיעוטי", "כתיבי", "מעין", "מים", "ובור", "מים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev needsCover (likeWater wildOrBird : Bool) : Bool := wildOrBird && !likeWater
abbrev purifies (isWater calledWater : Bool) (exclusions : Nat) : Bool := isWater || (calledWater && decide (exclusions < 2))

theorem textualCase (w : Bool) :
    ((words.drop 12).take 5 = ["מה", "מים", "לא", "בעי", "כסוי"]) ∧
    (needsCover true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    ((words.drop 57).take 3 = ["תרי", "מיעוטי", "כתיבי"]) ∧
    (purifies false c 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BloodPouredLikeWaterNotForImmersion
