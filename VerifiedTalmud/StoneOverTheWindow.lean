import VerifiedTalmud.Catalog
/-! 11a:2–4. He placed the stone unchanged over a window (first flag); he has misused it only if he dwelt under it (second flag), since only then did he benefit. There the agent knew he also held consecrated coins (first flag) and should have examined them before acting (second flag); in the stone case he had no such knowledge. -/
namespace Talmud.StoneOverTheWindow
open Catalog

def paragraph2 : List String := ["אלא", "מסיפא", "בנאה", "בתוך", "ביתו", "הרי", "זה", "לא", "מעל", "עד", "שידור", "תחתיה", "בשוה", "פרוטה", "מכדי", "שנויי", "שנייה", "מה", "לי", "דר", "ומה", "לי", "לא", "דר", "היינו", "כהררין", "התלויין", "בשערה"]
def paragraph3 : List String := ["ומאי", "קושיא", "דלמא", "לכדרב", "דאמר", "רב", "כגון", "שהניחה", "על", "פי", "ארובה", "אי", "דר", "ביה", "אין", "לא", "דר", "ביה", "לא"]
def paragraph4 : List String := ["אלא", "לעולם", "כדרבא", "ודקא", "קשיא", "לך", "מידי", "דהוה", "אמוציא", "מעות", "הקדש", "לחולין", "התם", "מידע", "ידע", "דאיכא", "זוזי", "דהקדש", "איבעי", "ליה", "לעיוני", "הכא", "מי", "ידע", "היינו", "כהררין", "התלויין", "בשערה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev misusedStone (placedUnchanged dwelt : Bool) := placedUnchanged && dwelt
abbrev shouldHaveChecked (knewConsecratedCoins : Bool) (agentActed : Bool) := knewConsecratedCoins && agentActed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 31).take 3 = ["לכדרב", "דאמר", "רב"]) else
  if p = «rava» then decide ((words.drop 49).take 1 = ["כדרבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["כגון", "שהניחה", "על", "פי", "ארובה"]) ∧
    (misusedStone true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 59).take 6 = ["התם", "מידע", "ידע", "דאיכא", "זוזי", "דהקדש"]) ∧
    (shouldHaveChecked k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.StoneOverTheWindow
