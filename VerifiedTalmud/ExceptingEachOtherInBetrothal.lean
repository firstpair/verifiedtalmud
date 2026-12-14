import VerifiedTalmud.Catalog
/-! 82b:11–14. The first flag records that the first betrothal takes effect, the second that the second betrothal excepted the first man; then the second betrothal adds no prohibition. When the second man betrothed her without an exception, his betrothal forbids her to the first, so both betrothals took effect. -/
namespace Talmud.ExceptingEachOtherInBetrothal
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "אם", "תמצא", "לומר", "איתא", "לדרבי", "אבא"]
def paragraph12 : List String := ["בא", "ראובן", "וקידשה", "חוץ", "משמעון", "ובא", "שמעון", "וקידשה", "חוץ", "מראובן", "ומתו", "שניהם", "מתיבמת", "ללוי", "ואין", "אני", "קורא", "בה", "אשת", "שני", "מתים"]
def paragraph13 : List String := ["מאי", "טעמא", "קידושי", "דראובן", "אהנו", "קידושי", "דשמעון", "לא", "אהנו"]
def paragraph14 : List String := ["ואלא", "אשת", "שני", "מתים", "היכי", "משכחת", "לה", "כגון", "שבא", "ראובן", "וקידשה", "חוץ", "משמעון.", "ובא", "שמעון", "וקידשה", "סתם", "דקידושי", "ראובן", "אהנו", "למיסרא", "אעלמא", "וקידושי", "דשמעון", "אהנו", "למיסרא", "אראובן"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev wifeOfTwoDead (firstTakes secondExceptsFirst : Bool) := firstTakes && !secondExceptsFirst

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-abba» then decide ((words.drop 6).take 2 = ["לדרבי", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 22).take 7 = ["ואין", "אני", "קורא", "בה", "אשת", "שני", "מתים"]) ∧
    (wifeOfTwoDead true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 51).take 4 = ["ובא", "שמעון", "וקידשה", "סתם"]) ∧
    (wifeOfTwoDead true false = true ∧ wifeOfTwoDead false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExceptingEachOtherInBetrothal
