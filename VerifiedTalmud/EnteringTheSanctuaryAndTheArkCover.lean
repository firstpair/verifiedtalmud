import VerifiedTalmud.Catalog
/-! 27b:8–9. The flags mark Rabbi Yehuda’s view, entry before the ark cover, and entry inside the curtain. For him only “before the ark cover” carries death; the Sanctuary and inside the curtain carry the lesser prohibition. Same flags. The Rabbis: if inside the curtain were only a prohibition the verse would be superfluous, so entry inside the curtain is already punished by death. -/
namespace Talmud.EnteringTheSanctuaryAndTheArkCover
open Catalog

def paragraph8 : List String := ["ור'", "יהודה", "סבר", "אל", "הקודש", "ומבית", "לפרכת", "בלא", "יבא", "ואל", "פני", "הכפרת", "בלא", "ימות"]
def paragraph9 : List String := ["מ\"ט", "דרבנן", "אי", "ס\"ד", "כדקאמר", "ר'", "יהודה", "לכתוב", "רחמנא", "אל", "הקודש", "ואל", "פני", "הכפרת", "ולא", "בעי", "מבית", "לפרכת", "ואנא", "אמינא", "היכל", "מיחייב", "מבית", "לפרכת", "מבעיא", "מבית", "הפרכת", "דכתב", "רחמנא", "למה", "לי", "ש\"מ", "במיתה"]

def words : List String := paragraph8 ++ paragraph9
abbrev deathPenalty (yehudaView beforeCover insideCurtain : Bool) : Bool := if yehudaView then beforeCover else (beforeCover || insideCurtain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  false

theorem textualCase (a i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 6 = ["אל", "הקודש", "ומבית", "לפרכת", "בלא", "יבא"]) ∧
    (deathPenalty true a i = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 8 = ["מבית", "הפרכת", "דכתב", "רחמנא", "למה", "לי", "ש\"מ", "במיתה"]) ∧
    (deathPenalty false a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EnteringTheSanctuaryAndTheArkCover
