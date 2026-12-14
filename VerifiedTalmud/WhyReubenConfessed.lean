import VerifiedTalmud.Catalog
/-! 7b:11–12. Each clause answers a further need: his bones, entry to the heavenly academy, debating with the Sages, and conclusions in line with the law. Judah confessed so that Tamar would not be burned. Reuben saved no one, and confessed so that his brothers would not be suspected. -/
namespace Talmud.WhyReubenConfessed
open Catalog

def paragraph11 : List String := ["מיד", "(דברים", "לג,", "ז)", "שמע", "ה'", "קול", "יהודה", "על", "איבריה", "לשפא", "ולא", "הוה", "קא", "מעיילין", "ליה", "למתיבתא", "דרקיעא", "(דברים", "לג,", "ז)", "ואל", "עמו", "תביאנו", "ולא", "הוה", "קא", "ידע", "משקל", "ומטרח", "בשמעתא", "בהדי", "רבנן", "(דברים", "לג,", "ז)", "ידיו", "רב", "לו", "לא", "הוה", "קא", "סלקא", "ליה", "שמעתא", "אליבא", "דהילכתא", "(דברים", "לג,", "ז)", "ועזר", "מצריו", "תהיה"]
def paragraph12 : List String := ["בשלמא", "יהודה", "דאודי", "כי", "היכי", "דלא", "תישרף", "תמר", "אלא", "ראובן", "למה", "ליה", "דאודי", "והאמר", "רב", "ששת", "חציף", "עלי", "(בר", "ישראל)", "דמפריט", "חטאיה", "כי", "היכי", "דלא", "ליחשדו", "אחוהי"]

def words : List String := paragraph11 ++ paragraph12
abbrev confessionProper (savesAnother clearsOthers : Bool) := savesAnother || clearsOthers

def inPassage (p : Person) : Bool :=
  if p = «judah» then decide ((words.drop 6).take 2 = ["קול", "יהודה"]) else
  if p = «tamar» then decide ((words.drop 59).take 2 = ["תישרף", "תמר"]) else
  if p = «reuben» then decide ((words.drop 62).take 2 = ["ראובן", "למה"]) else
  if p = «rav-sheshet» then decide ((words.drop 67).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «judah» = true ∧
     inPassage «tamar» = true ∧
     inPassage «reuben» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 5 = ["קול", "יהודה", "על", "איבריה", "לשפא"] ∧
     (words.drop 21).take 3 = ["ואל", "עמו", "תביאנו"] ∧
     (words.drop 36).take 3 = ["ידיו", "רב", "לו"] ∧
     (words.drop 50).take 3 = ["ועזר", "מצריו", "תהיה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «judah» = true ∧
     inPassage «tamar» = true ∧
     inPassage «reuben» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 75).take 5 = ["כי", "היכי", "דלא", "ליחשדו", "אחוהי"]) ∧
    (confessionProper false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyReubenConfessed
