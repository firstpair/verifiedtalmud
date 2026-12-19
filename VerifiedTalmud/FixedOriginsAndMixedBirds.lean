import VerifiedTalmud.Catalog
/-! 73b:1, 73b:6–7, 73b:8–9. Distinguish a fixed source from a separated item under a strict majority. This only explains the proposal, since Rava raises a further safeguard. In Rav Huna bar Yehuda’s objection assume equal numbers of the two sorts. All in one zone secures half. A split can put both sorts in the wrong zone. Hold the original ground of disqualification fixed. Vary whether living offerings can be rejected. The answers coincide for slaughtered animals. -/
namespace Talmud.FixedOriginsAndMixedBirds
open Catalog

def paragraph1 : List String := ["וכל", "קבוע", "כמחצה", "על", "מחצה", "דמי", "אלא", "ניכבשינהו", "דניידי", "ונימא", "כל", "דפריש", "מרובא", "פריש"]
def paragraph6 : List String := ["במה", "דברים", "אמורים", "בכהן", "נמלך", "אבל", "בכהן", "שאין", "נמלך", "עשאן", "למעלה", "מחצה", "כשר", "ומחצה", "פסול"]
def paragraph7 : List String := ["למטה", "מחצה", "כשר", "ומחצה", "פסול", "אחת", "למטה", "ואחת", "למעלה", "שניהן", "פסולות", "שאני", "אומר", "חטאת", "קריבה", "למעלה", "ועולה", "קריבה", "למטה"]
def paragraph8 : List String := ["אלא", "הא", "כמאן", "דאמר", "בעלי", "חיים", "נדחין", "הא", "כמאן", "דאמר", "בעלי", "חיים", "אינן", "נידחין"]
def paragraph9 : List String := ["הרי", "שחוטין", "דלכולי", "עלמא", "נידחין"]

def words : List String := paragraph1 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context73ap9 : List String := ["ונמשוך", "ונקרב", "חד", "מינייהו", "ונימא", "כל", "דפריש", "מרובא", "פריש", "נמשוך", "הוה", "לה", "קבוע"]
def context73bp5 : List String := ["אמר", "רבא", "השתא", "דאמרי", "רבנן", "לא", "נקריב", "אי", "נקריב", "לא", "מרצי", "איתיביה", "רב", "הונא", "בר", "יהודה", "לרבא", "חטאת", "שנתערבה", "בעולה", "ועולה", "שנתערבה", "בחטאת", "אפי'", "אחת", "בריבוא", "ימותו", "כולן"]
def context73bp4 : List String := ["משום", "שמא", "יבאו", "י'", "כהנים", "בבת", "אחת", "ויקחו", "בעשרה", "כהנים", "בבת", "אחת", "מי", "אפשר", "אלא", "אמר", "רבא", "משום", "קבוע"]
def majority (fixed : Bool) (good bad : Nat) := !fixed && decide (bad < good)
def certain (bothAbove bothBelow : Bool) (half : Nat) := if bothAbove != bothBelow then half else 0
def postponed (alive rejectLive : Bool) := !alive || rejectLive
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context73bp5.drop 0).take 7 = ["אמר", "רבא", "השתא", "דאמרי", "רבנן", "לא", "נקריב"]) else
  if p = «rav-huna-bar-yehuda» then decide ((context73bp5.drop 11).take 6 = ["איתיביה", "רב", "הונא", "בר", "יהודה", "לרבא"]) else
  false

theorem moving (bad good : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["וכל", "קבוע", "כמחצה", "על", "מחצה", "דמי"]) ∧
    (((context73ap9.drop 9).take 4 = ["נמשוך", "הוה", "לה", "קבוע"] ∧ (context73bp4.drop 14).take 5 = ["אלא", "אמר", "רבא", "משום", "קבוע"]) ∧ (bad < good → majority false good bad = true ∧ majority true good bad = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [majority]

theorem birdPairs (n : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 4 = ["עשאן", "למעלה", "מחצה", "כשר"] ∧
     (words.drop 34).take 6 = ["אחת", "למטה", "ואחת", "למעלה", "שניהן", "פסולות"]) ∧
    (certain true false n = n ∧ certain false true n = n ∧ certain false false n = 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl⟩

theorem living (view : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 3 = ["בעלי", "חיים", "נדחין"] ∧
     (words.drop 62).take 5 = ["הרי", "שחוטין", "דלכולי", "עלמא", "נידחין"]) ∧
    (postponed true view = view ∧ postponed false view = true) := by
  refine ⟨by decide, ?_⟩
  cases view <;> decide

end Talmud.FixedOriginsAndMixedBirds
