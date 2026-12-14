import VerifiedTalmud.Catalog
/-! 64b:8–10. Number the days of purification, with the offering due at their completion. The flags mark one who still needs an offering and one who needs only sunset. Sunset comes of itself, unlike the offering that Rav Kahana points to. -/
namespace Talmud.SunsetComesOfItself
open Catalog

def paragraph8 : List String := ["ת\"ל", "(ויקרא", "יב,", "ו)", "ובמלאת", "ימי", "טהרה", "ביום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]
def paragraph9 : List String := ["אמר", "רב", "כהנא", "שאני", "הכא", "דמחסרא", "קרבן", "התם", "נמי", "מחסרא", "הערב", "שמש"]
def paragraph10 : List String := ["א\"ל", "אביי", "שימשא", "ממילא", "ערבא:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev lacking (needsOffering needsSunset : Bool) := needsOffering

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 1 = ["אביי"]) else
  false

theorem textualCase (day full : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 7 = ["ביום", "מלאת", "תביא", "תוך", "מלאת", "לא", "תביא"]) ∧
    (day < full → ¬ (day ≥ full)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 28).take 2 = ["שימשא", "ממילא"]) ∧
    (lacking false s = false ∧ lacking true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SunsetComesOfItself
