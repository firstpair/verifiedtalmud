import VerifiedTalmud.Catalog
/-! 47b:13–14. Rabbi Yosei (ben Ḥalafta, the Tanna) says even a minor lying in a cradle is counted for a zimmun. The flag marks such an infant. The mishna excludes women, slaves and minors from a zimmun. The flags mark each class. -/
namespace Talmud.YoseOnTheInfantInTheCradle
open Catalog

def paragraph13 : List String := ["נשים", "ועבדים", "וקטנים", "אין", "מזמנין", "עליהן:", "אמר", "רבי", "יוסי", "קטן", "המוטל", "בעריסה", "מזמנין", "עליו"]
def paragraph14 : List String := ["והא", "תנן", "נשים", "ועבדים", "וקטנים", "אין", "מזמנין", "עליהם"]

def words : List String := paragraph13 ++ paragraph14
abbrev counted (p : Person) (minorInCradle : Bool) : Bool := decide (p = «rabbi-yose-b-chalafta») && minorInCradle
abbrev mishnaExcludes (women slaves minors : Bool) : Bool := women || slaves || minors

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["אמר", "רבי", "יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 5 = ["קטן", "המוטל", "בעריסה", "מזמנין", "עליו"]) ∧
    (counted «rabbi-yose-b-chalafta» c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 6 = ["נשים", "ועבדים", "וקטנים", "אין", "מזמנין", "עליהם"]) ∧
    (mishnaExcludes w s true = true ∧ mishnaExcludes false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.YoseOnTheInfantInTheCradle
