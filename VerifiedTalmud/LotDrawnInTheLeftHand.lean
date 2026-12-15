import VerifiedTalmud.Catalog
/-! 40b:4–6. The first flag says the lot for God came up in the left hand, the second that moving it would give the heretics an opening. Rabbi Akiva forbids it for that reason alone, which is what the Gemara infers from. The first flag says the lot is moved from its goat, the second that lot and goat are moved together. Rava reads the question as moving both lot and goat to the right side, which leaves the designation of the goat unchanged. -/
namespace Talmud.LotDrawnInTheLeftHand
open Catalog

def paragraph4 : List String := ["ת\"ש", "שאלו", "תלמידיו", "את", "רבי", "עקיבא", "עלה", "בשמאל", "מהו", "שיחזור", "לימין", "אמר", "להן", "אל", "תתנו", "מקום", "לצדוקים", "לרדות"]
def paragraph5 : List String := ["טעמא", "דאל", "תתנו", "מקום", "לצדוקים", "לרדות", "הא", "לאו", "הכי", "מהדרינן", "ליה", "והא", "אמרת", "הגרלה", "מעכבא", "וכיון", "דקבעתיה", "שמאל", "היכי", "מהדרינן", "ליה"]
def paragraph6 : List String := ["אמר", "רבא", "הכי", "קאמרי", "עלה", "הגורל", "בשמאל", "מהו", "שיחזירו", "לו", "ולשעירו", "לימין", "אמר", "להם", "אל", "תתנו", "מקום", "לצדוקים", "לרדות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayTransfer (drawnInLeft hereticConcern : Bool) : Bool := !drawnInLeft || !hereticConcern
abbrev keepsDesignation (lotSwitched movedTogether : Bool) : Bool := !lotSwitched || movedTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 3 = ["את", "רבי", "עקיבא"]) else
  if p = «rava» then decide ((words.drop 39).take 4 = ["אמר", "רבא", "הכי", "קאמרי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["אל", "תתנו", "מקום", "לצדוקים", "לרדות"]) ∧
    (mayTransfer true true = false ∧ mayTransfer false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 8 = ["עלה", "הגורל", "בשמאל", "מהו", "שיחזירו", "לו", "ולשעירו", "לימין"]) ∧
    (keepsDesignation s true = true ∧ keepsDesignation true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LotDrawnInTheLeftHand
