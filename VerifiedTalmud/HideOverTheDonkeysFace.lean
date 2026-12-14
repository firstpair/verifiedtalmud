import VerifiedTalmud.Catalog
/-! 7b:12–13. A true flag classes it as mere waste and not as flesh. A true flag means the child is alive. -/
namespace Talmud.HideOverTheDonkeysFace
open Catalog

def paragraph12 : List String := ["אמר", "רב", "הונא", "עור", "הבא", "כנגד", "פניו", "של", "חמור", "מותר", "מ\"ט", "פירשא", "בעלמא", "הוא"]
def paragraph13 : List String := ["א\"ל", "רב", "חסדא", "תניא", "דמסייע", "לך", "עור", "הבא", "כנגד", "פניו", "של", "אדם", "בין", "חי", "בין", "מת", "טהור", "מאי", "לאו", "בין", "הוא", "חי", "ואמו", "חיה", "בין", "הוא", "מת", "ואמו", "מתה"]

def words : List String := paragraph12 ++ paragraph13
abbrev permitted (mereWaste : Bool) := mereWaste
abbrev pure (alive : Bool) := alive || !alive

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 1 = ["חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 3 = ["פירשא", "בעלמא", "הוא"]) ∧
    (permitted w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 5 = ["בין", "חי", "בין", "מת", "טהור"]) ∧
    (pure a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HideOverTheDonkeysFace
