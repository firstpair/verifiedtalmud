import VerifiedTalmud.Catalog
/-! 89b:12–13. The flags mark that Abraham walks in integrity and that Satan’s words dissuade him. Walking in integrity, he continues whatever Satan argues. The flags mark that the speaker is a liar and that this statement is true. The punishment of a liar is that he is not believed even when he speaks the truth. Isaac is named in Satan’s claim. -/
namespace Talmud.SatanOnTheRoadToMoriah
open Catalog

def paragraph12 : List String := ["קדמו", "שטן", "לדרך", "אמר", "לו", "(איוב", "ד,", "ב)", "הנסה", "דבר", "אליך", "תלאה", "הנה", "יסרת", "רבים", "וידים", "רפות", "תחזק", "כושל", "יקימון", "מליך", "כי", "עתה", "תבא", "אליך", "ותלא", "אמר", "לו", "(תהלים", "כו,", "יא)", "אני", "בתומי", "אלך"]
def paragraph13 : List String := ["אמר", "לו", "הלא", "יראתך", "כסלתך", "אמר", "לו", "זכר", "נא", "מי", "הוא", "נקי", "אבד", "כיון", "דחזא", "דלא", "קא", "שמיע", "ליה", "אמר", "ליה", "ואלי", "דבר", "יגונב", "כך", "שמעתי", "מאחורי", "הפרגוד", "השה", "לעולה", "ואין", "יצחק", "לעולה", "אמר", "לו", "כך", "עונשו", "של", "בדאי", "שאפילו", "אמר", "אמת", "אין", "שומעין", "לו"]

def words : List String := paragraph12 ++ paragraph13
abbrev keepsGoing (integrity dissuaded : Bool) : Bool := integrity || !dissuaded
abbrev believed (liar spokeTruth : Bool) : Bool := !liar && spokeTruth

def inPassage (p : Person) : Bool :=
  if p = «isaac» then decide ((words.drop 65).take 1 = ["יצחק"]) else
  false

theorem textualCase (i d : Bool) :
    (inPassage «isaac» = true ∧
     (words.drop 31).take 3 = ["אני", "בתומי", "אלך"]) ∧
    (i = true → keepsGoing i d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «isaac» = true ∧
     (words.drop 69).take 10 = ["כך", "עונשו", "של", "בדאי", "שאפילו", "אמר", "אמת", "אין", "שומעין", "לו"]) ∧
    (believed true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SatanOnTheRoadToMoriah
