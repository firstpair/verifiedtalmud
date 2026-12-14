import VerifiedTalmud.Catalog
/-! 46a:4–6. The flags mark the view of Rabbi Eliezer, the sprinkling of blood, the shaving and the waving. For the Rabbis even shaving does not hold back the nazirite once blood is sprinkled, so waving certainly does not. Rabbi Eliezer permits wine only after all the rites; Rav teaches that waving is among them although it is only a remnant of the commandment for atonement. Without waving the nazirite may not drink. -/
namespace Talmud.WineAfterOneSprinklingOrAll
open Catalog

def paragraph4 : List String := ["אימא", "עד", "דאיכא", "תרווייהו", "אי", "הכי", "גז\"ש", "למה", "לי:"]
def paragraph5 : List String := ["אמר", "רב", "תנופה", "בנזיר", "מעכבת", "אליבא", "דמאן", "אילימא", "אליבא", "דרבנן", "תגלחת", "אמרי", "רבנן", "לא", "מעכבא", "תנופה", "מיבעיא"]
def paragraph6 : List String := ["אלא", "אליבא", "דרבי", "אליעזר", "פשיטא", "האמר", "ר\"א", "אחר", "מעשים", "כולם", "מהו", "דתימא", "כיון", "דלענין", "כפרה", "שירי", "מצוה", "היא", "הכא", "נמי", "לא", "תעכב", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev wineAllowed (followsEliezer bloodSprinkled shaved waved : Bool) := if followsEliezer then bloodSprinkled && shaved && waved else bloodSprinkled

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 9).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (s w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 7 = ["תגלחת", "אמרי", "רבנן", "לא", "מעכבא", "תנופה", "מיבעיא"]) ∧
    (wineAllowed false true s w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 5 = ["אלא", "אליבא", "דרבי", "אליעזר", "פשיטא"]) ∧
    (wineAllowed true b s false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.WineAfterOneSprinklingOrAll
