import VerifiedTalmud.Catalog
/-! 10a:11–13. The first flag says the verse mentions a finger, the second that it mentions the priest. Taking the handful mentions only the priest, yet a handful taken with the left hand is disqualified, so requiring both cannot be right. Either word alone restricts the act to the right hand; only when neither is written is the left hand not excluded by this rule. -/
namespace Talmud.FingerOrPriesthood
open Catalog

def paragraph11 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "שמעון", "בן", "לקיש", "כל", "מקום", "שנאמרה", "אצבע", "וכהונה", "אינה", "אלא", "ימין"]
def paragraph12 : List String := ["קס\"ד", "אצבע", "וכהונה", "בעינן", "כדכתיב", "(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת", "באצבעו", "וגמר", "ממצורע", "דכתיב", "(ויקרא", "יד,", "טז)", "וטבל", "הכהן", "את", "אצבעו", "הימנית", "הרי", "קמיצה", "דלא", "כתיבא", "בה", "אלא", "כהונה", "ותנן", "קמץ", "בשמאל", "פסול"]
def paragraph13 : List String := ["אמר", "רבא", "או", "אצבע", "או", "כהונה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev bothNeeded (finger priesthood : Bool) : Bool := finger && priesthood
abbrev rightHandOnly (finger priesthood : Bool) : Bool := finger || priesthood

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rava» then decide ((words.drop 54).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 50).take 3 = ["קמץ", "בשמאל", "פסול"]) ∧
    (bothNeeded false true = false ∧ rightHandOnly false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 55).take 4 = ["או", "אצבע", "או", "כהונה"]) ∧
    (rightHandOnly a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FingerOrPriesthood
