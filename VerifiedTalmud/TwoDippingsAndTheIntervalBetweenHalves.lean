import VerifiedTalmud.Catalog
/-! 114b:3–5. Reish Lakish argues from repetition at 114b:1. The reply supplies an independent reason for repetition, a distinction for children. Compare the two rules on an initially unintended eating. Under the cited baraita, intent adds no condition. For two half measures, the permitted interval includes the time to eat a half loaf. -/
namespace Talmud.TwoDippingsAndTheIntervalBetweenHalves
open Catalog

def paragraph3 : List String := ["וכי", "תימא", "א\"כ", "לישמעינן", "שאר", "ירקות", "אי", "אשמעינן", "שאר", "ירקות", "הוה", "אמינא", "היכא", "דאיכא", "שאר", "ירקות", "הוא", "דבעינן", "תרי", "טיבולי", "אבל", "חזרת", "לחודא", "לא", "בעי", "תרי", "טיבולי", "קמשמע", "לן", "דאפי'", "חזרת", "בעינן", "תרי", "טיבולי", "כי", "היכי", "דליהוי", "ביה", "היכירא", "לתינוקות"]
def paragraph4 : List String := ["ועוד", "תניא", "אכלן", "דמאי", "יצא", "אכלן", "בלא", "מתכוין", "יצא", "אכלן", "לחצאין", "יצא"]
def paragraph5 : List String := ["ובלבד", "שלא", "ישהא", "בין", "אכילה", "לחבירתה", "יותר", "מכדי", "אכילת", "פרס"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def context114bp1 : List String := ["אמר", "ר\"ל", "זאת", "אומרת", "מצות", "צריכות", "כוונה", "כיון", "דלא", "בעידן", "חיובא", "דמרור", "הוא", "דאכיל", "ליה", "בבורא", "פה\"א", "הוא", "דאכיל", "ליה", "ודילמא", "לא", "איכוון", "למרור", "הלכך", "בעי", "למהדר", "לאטבולי", "לשם", "מרור", "דאי", "סלקא", "דעתך", "מצוה", "לא", "בעיא", "כוונה", "למה", "לך", "תרי", "טיבולי", "והא", "טביל", "ליה", "חדא", "זימנא"]
abbrev repeat2017 (intentRequired intended distinction : Bool) := (intentRequired && !intended) || distinction
abbrev combine2017 (first second limit : Nat) := first ≤ second ∧ second ≤ first + limit
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context114bp1.drop 1).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 11 = ["דאפי'", "חזרת", "בעינן", "תרי", "טיבולי", "כי", "היכי", "דליהוי", "ביה", "היכירא", "לתינוקות"]) ∧
    (repeat2017 true false d = repeat2017 false false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b k : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 7 = ["אכלן", "בלא", "מתכוין", "יצא", "אכלן", "לחצאין", "יצא"] ∧
     (words.drop 52).take 10 = ["ובלבד", "שלא", "ישהא", "בין", "אכילה", "לחבירתה", "יותר", "מכדי", "אכילת", "פרס"]) ∧
    ((combine2017 a b k ∧ ¬ combine2017 a (b+1) k) ↔ b = a+k) := by
  refine ⟨by decide, ?_⟩
  unfold combine2017
  omega

end Talmud.TwoDippingsAndTheIntervalBetweenHalves
