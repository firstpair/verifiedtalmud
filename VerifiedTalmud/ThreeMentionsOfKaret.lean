import VerifiedTalmud.Catalog
/-! 64b:17–18. One mention each for typical worship, atypical worship and Molekh: three. The flags mark worship in the typical manner, in an atypical manner, and Molekh. An atypical act alone already carries karet. -/
namespace Talmud.ThreeMentionsOfKaret
open Catalog

def paragraph17 : List String := ["אמר", "רבי", "יוסי", "בר'", "חנינא", "שלש", "כריתות", "בע\"ז", "למה"]
def paragraph18 : List String := ["אחת", "לכדרכה", "ואחת", "לשלא", "כדרכה", "ואחת", "למולך"]

def words : List String := paragraph17 ++ paragraph18
abbrev karetMentions (typical atypical molekh : Nat) : Nat := typical + atypical + molekh
abbrev karetFor (typical atypical molekh : Bool) : Bool := typical || atypical || molekh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 5).take 2 = ["שלש", "כריתות"]) ∧
    (a = 1 → b = 1 → c = 1 → karetMentions a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold karetMentions
  omega

theorem consequence (t m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 9).take 7 = ["אחת", "לכדרכה", "ואחת", "לשלא", "כדרכה", "ואחת", "למולך"]) ∧
    (karetFor t true m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.ThreeMentionsOfKaret
