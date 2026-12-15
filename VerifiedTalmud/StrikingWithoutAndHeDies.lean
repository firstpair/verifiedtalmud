import VerifiedTalmud.Catalog
/-! 84b:3–5. The first flag marks the view that strangulation is lighter than the sword, the second the case of killing a parent. Under that view killing a parent would bring the lighter death, which is absurd. The first flag marks a verse that adds “and he dies”, the second a blow. Where striking is written without “and he dies”, it does not mean a killing blow. -/
namespace Talmud.StrikingWithoutAndHeDies
open Catalog

def paragraph3 : List String := ["אימא", "עד", "דקטיל", "ליה", "מיקטל", "ס\"ד", "קטל", "חד", "בסייף", "ואביו", "בחנק"]
def paragraph4 : List String := ["הניחא", "למ\"ד", "חנק", "קל", "אלא", "למאן", "דאמר", "חנק", "חמור", "מאי", "איכא", "למימר"]
def paragraph5 : List String := ["אלא", "מדכתיב", "(שמות", "כא,", "יב)", "מכה", "איש", "ומת", "מות", "יומת", "וכתיב", "(במדבר", "לה,", "כא)", "או", "באיבה", "הכהו", "בידו", "וימות", "שמע", "מינה", "כל", "היכא", "דאיכא", "הכאה", "סתם", "לאו", "מיתה", "הוא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev deathMeant (saysDies struck : Bool) : Bool := struck && saysDies
abbrev absurdIfOnlyKilling (strangulationLighter killedParent : Bool) : Bool := killedParent && strangulationLighter

theorem textualCase (s : Bool) :
    ((words.drop 11).take 4 = ["הניחא", "למ\"ד", "חנק", "קל"]) ∧
    (absurdIfOnlyKilling s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 44).take 8 = ["כל", "היכא", "דאיכא", "הכאה", "סתם", "לאו", "מיתה", "הוא"]) ∧
    (deathMeant false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StrikingWithoutAndHeDies
