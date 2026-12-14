import VerifiedTalmud.Catalog
/-! 73b:6–7. Count words: the student’s greeting has four and the teacher’s two. Rabbi Yosei, taken as ben Ḥalafta, accepts only the shorter interval. In Rava’s ruling contradiction is the start of refutation, so the first flag does not change the outcome. -/
namespace Talmud.TwoGreetingsTwoIntervals
open Catalog

def paragraph6 : List String := ["אמרי", "תרי", "תוך", "כדי", "דיבור", "הוי", "חד", "כדי", "שאילת", "תלמיד", "לרב", "וחד", "כדי", "שאילת", "הרב", "לתלמיד", "כי", "לית", "ליה", "לרבי", "יוסי", "כדי", "שאילת", "תלמיד", "לרב", "שלום", "עליך", "רבי", "ומורי", "דנפיש", "כדי", "שאילת", "הרב", "לתלמיד", "שלום", "עליך", "אית", "ליה:"]
def paragraph7 : List String := ["אמר", "רבא", "עדים", "שהוכחשו", "ולבסוף", "הוזמו", "נהרגין", "דהכחשה", "תחילת", "הזמה", "היא", "אלא", "שלא", "נגמרה"]

def words : List String := paragraph6 ++ paragraph7
abbrev executed (contradictedFirst refutedLater : Bool) := refutedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["לרבי", "יוסי"]) else
  if p = «rava» then decide ((words.drop 38).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s t : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["שלום", "עליך", "רבי", "ומורי"] ∧
     (words.drop 34).take 3 = ["שלום", "עליך", "אית"]) ∧
    (s = 4 → t = 2 → t < s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 5 = ["עדים", "שהוכחשו", "ולבסוף", "הוזמו", "נהרגין"]) ∧
    (executed c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoGreetingsTwoIntervals
