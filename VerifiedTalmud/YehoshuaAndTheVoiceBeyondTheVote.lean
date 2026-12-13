import VerifiedTalmud.Catalog
/-! 59b:4–5. This is a counterfactual comparison. If one side already trails, adding one vote to that side can at most tie the count. The text itself excludes the heavenly voice from the decision. The final four words form two consecutive copies of one two-word response. Its first and second words differ, ruling out a repetition of a single word. -/
namespace Talmud.YehoshuaAndTheVoiceBeyondTheVote
open Catalog

def paragraph4 : List String := ["חזר", "ואמר", "להם", "אם", "הלכה", "כמותי", "מן", "השמים", "יוכיחו", "יצאתה", "בת", "קול", "ואמרה", "מה", "לכם", "אצל", "ר\"א", "שהלכה", "כמותו", "בכ\"מ"]
def paragraph5 : List String := ["עמד", "רבי", "יהושע", "על", "רגליו", "ואמר", "(דברים", "ל,", "יב)", "לא", "בשמים", "היא", "מאי", "לא", "בשמים", "היא", "אמר", "רבי", "ירמיה", "שכבר", "נתנה", "תורה", "מהר", "סיני", "אין", "אנו", "משגיחין", "בבת", "קול", "שכבר", "כתבת", "בהר", "סיני", "בתורה", "(שמות", "כג,", "ב)", "אחרי", "רבים", "להטות", "אשכחיה", "רבי", "נתן", "לאליהו", "א\"ל", "מאי", "עביד", "קוב\"ה", "בההיא", "שעתא", "א\"ל", "קא", "חייך", "ואמר", "נצחוני", "בני", "נצחוני", "בני"]

def words : List String := paragraph4 ++ paragraph5
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def ending := (words.drop (words.length-4)).map letters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 37).take 2 = ["רבי", "ירמיה"]) else
  if p = «elijah» then decide ((words.drop 63).take 1 = ["לאליהו"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 29).take 3 = ["לא", "בשמים", "היא"] ∧
     (words.drop 44).take 5 = ["אין", "אנו", "משגיחין", "בבת", "קול"] ∧
     (words.drop 57).take 3 = ["אחרי", "רבים", "להטות"]) ∧
    (a < b → a+1 ≤ b ∧ (a+1 = b ↔ b-a = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 60).take 4 = ["אשכחיה", "רבי", "נתן", "לאליהו"] ∧
     (words.drop 71).take 3 = ["קא", "חייך", "ואמר"] ∧
     (words.drop 74).take 4 = ["נצחוני", "בני", "נצחוני", "בני"]) ∧
    (ending.take 2 = ending.drop 2 ∧ ending[0]? ≠ ending[1]? ∧ ending.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehoshuaAndTheVoiceBeyondTheVote
