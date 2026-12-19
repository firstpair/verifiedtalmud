import VerifiedTalmud.Catalog
/-! 16b:1–5. Once. One. -/
namespace Talmud.ForgetsEssenceOfSabbath
open Catalog

def paragraph1 : List String := ["מסתברא", "שגגת", "שבת", "וזדון", "מלאכות", "פשיטא", "ליה", "דימים", "שבינתיים", "הויין", "ידיעה", "לחלק", "וזדון", "שבת", "ושגגת", "מלאכות", "הוא", "דבעי", "מיניה", "כגופין", "דמיין", "או", "לאו"]
def paragraph2 : List String := ["ופשיט", "ליה", "דזדון", "שבת", "ושגגת", "מלאכות", "כגופין", "דמיין", "ולא", "קביל", "מיניה", "ופשט", "ליה", "דולדי", "מלאכות", "כמלאכות", "דמיין", "ולא", "קביל", "מיניה"]
def paragraph3 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתנן", "כלל", "גדול", "אמרו", "בשבת", "כל", "השוכח", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "אינו", "חייב", "אלא", "אחת"]
def paragraph4 : List String := ["היודע", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל", "שבת", "ושבת", "היודע", "שהוא", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל", "אב", "מלאכה", "ומלאכה"]
def paragraph5 : List String := ["ואילו", "חייב", "על", "כל", "אב", "מלאכה", "של", "כל", "שבת", "ושבת", "לא", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev once5221 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 43).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 53).take 4 = ["כל", "השוכח", "עיקר", "שבת"]) ∧
    (once5221 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 62).take 4 = ["אינו", "חייב", "אלא", "אחת"]) ∧
    (once5221 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForgetsEssenceOfSabbath
