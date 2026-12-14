import VerifiedTalmud.Catalog
/-! 16b:12–14. An individual man or woman is tried at the gates of the town. A whole city is not, and so needs the great court. The verse says one of your cities; the plural allows two. The variable is the number of cities declared together. -/
namespace Talmud.IdolatrousCityLimits
open Catalog

def paragraph12 : List String := ["ואין", "עושין", "עיר", "הנדחת:", "מנה\"מ", "אמר", "ר'", "חייא", "בר", "יוסף", "אמר", "רבי", "אושעיא", "דאמר", "קרא", "(דברים", "יז,", "ה)", "והוצאת", "את", "האיש", "ההוא", "או", "את", "האשה", "ההיא", "איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "העיר", "כולה", "לשעריך:"]
def paragraph13 : List String := ["אין", "עושין", "עיר", "הנדחת", "בספר:", "מ\"ט", "(דברים", "יג,", "יד)", "מקרבך", "אמר", "רחמנא", "ולא", "מן", "הספר:"]
def paragraph14 : List String := ["ולא", "שלש", "(ערי", "הנדחת):", "דכתיב", "אחת", "אבל", "עושין", "אחת", "או", "שתים", "דכתיב", "(דברים", "יג,", "יג)", "עריך", "תנו", "רבנן", "אחת", "אחת", "ולא", "שלש", "אתה", "אומר", "אחת", "ולא", "שלש", "או", "אינו", "אלא", "אחת", "ולא", "שתים", "כשהוא", "אומר", "עריך", "הרי", "שתים", "אמור", "הא", "מה", "אני", "מקיים", "אחת", "אחת", "ולא", "שלש"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev atLocalGate (individual wholeCity : Bool) := individual && !wholeCity

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 7).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 11).take 2 = ["רבי", "אושעיא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 26).take 11 = ["איש", "ואשה", "אתה", "מוציא", "לשעריך", "ואי", "אתה", "מוציא", "כל", "העיר", "כולה"]) ∧
    (atLocalGate true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Nat) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 72).take 3 = ["אחת", "ולא", "שלש"]) ∧
    (c ≤ 2 → c ≠ 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.IdolatrousCityLimits
