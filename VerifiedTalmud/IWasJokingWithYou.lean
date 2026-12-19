import VerifiedTalmud.Catalog
/-! 116a:3–8. Could say. The flag says whether a fisherman. -/
namespace Talmud.IWasJokingWithYou
open Catalog

def paragraph3 : List String := ["אם", "אמר", "לו", "אציל", "את", "שלך", "וכו':", "אמאי", "ונימא", "ליה", "משטה", "אני", "בך"]
def paragraph4 : List String := ["מי", "לא", "תניא", "הרי", "שהיה", "בורח", "מבית", "האסורין", "והיתה", "מעבורת", "לפניו", "אמר", "לו", "טול", "דינר", "והעבירני", "אין", "לו", "אלא", "שכרו", "אלמא", "אמר", "ליה", "משטה", "אני", "בך", "הכא", "נמי", "לימא", "ליה", "משטה", "אני", "בך"]
def paragraph5 : List String := ["הא", "לא", "דמי", "אלא", "לסיפא", "ואם", "אמר", "לו", "טול", "דינר", "זה", "בשכרך", "והעבירני", "נותן", "לו", "שכרו", "משלם"]
def paragraph6 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "רמי", "בר", "חמא", "בצייד", "השולה", "דגים", "מן", "הים", "וא\"ל", "אפסדתני", "כוורי", "בזוזא:"]
def paragraph7 : List String := ["שטף", "נהר", "חמורו", "וחמור", "חבירו", "שלו", "יפה", "מנה", "וכו':", "וצריכא", "דאי", "אשמעינן", "קמייתא", "התם", "הוא", "דכי", "פירש", "יהיב", "ליה", "דמי", "כוליה", "משום", "דבידים", "קא", "פסיד", "אבל", "הכא", "דממילא", "נימא", "אין", "לו", "אלא", "שכרו"]
def paragraph8 : List String := ["ואי", "אשמעינן", "סיפא", "הכא", "הוא", "דבסתמא", "אין", "לו", "אלא", "שכרו", "משום", "דממילא", "אבל", "התם", "דבידים", "אימא", "אפילו", "בסתמא", "יהיב", "ליה", "דמי", "כולה", "צריכא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev fullPay5006 (fisherman : Bool) : Bool := fisherman

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 69).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 8).take 5 = ["ונימא", "ליה", "משטה", "אני", "בך"]) ∧
    (fullPay5006 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 73).take 5 = ["בצייד", "השולה", "דגים", "מן", "הים"]) ∧
    (fullPay5006 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IWasJokingWithYou
