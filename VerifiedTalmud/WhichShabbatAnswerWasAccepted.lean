import VerifiedTalmud.Catalog
/-! 16b:8, 16b:12, 16b:13. Rabba takes the first issue to concern treating distinct Sabbaths as separate bodies. On this reading neither Rabbi Eliezer’s answer there nor the answer about derivative labors was accepted. Rav Ḥisda and Abaye agree about acceptance on the intervening days despite different accounts of the other premise. For repeated instances of the same labor in this setting, a split changes the count from the second occasion onward. Switching the question about Sabbaths changes the first response only. The view that derivatives count as independent primary labors still fails to gain acceptance. -/
namespace Talmud.WhichShabbatAnswerWasAccepted
open Catalog

def paragraph8 : List String := ["זדון", "שבת", "ושגגת", "מלאכות", "הוא", "דבעי", "אי", "כגופין", "דמיין", "ופשט", "ליה", "דכגופין", "דמיין", "ולדי", "מלאכות", "כמלאכות", "דמיין", "ותרוייהו", "לא", "קביל", "מיניה"]
def paragraph12 : List String := ["ופשיט", "ליה", "ימים", "שבינתיים", "הויין", "ידיעה", "לחלק", "וקביל", "מיניה"]
def paragraph13 : List String := ["ופשט", "ליה", "דולדי", "מלאכות", "כמלאכות", "דמיין", "ולא", "קביל", "מיניה"]
def context16bp3 : List String := ["אמר", "רבה", "מנא", "אמינא", "לה", "דתנן", "כלל", "גדול", "אמרו", "בשבת", "כל", "השוכח", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "אינו", "חייב", "אלא", "אחת"]
def context16bp7 : List String := ["אלא", "פשיטא", "ר\"ע", "היא", "וש\"מ", "שגגת", "שבת", "וזדון", "מלאכות", "פשיטא", "ליה", "דימים", "שבינתיים", "הויין", "ידיעה", "לחלק"]
def context16bp6 : List String := ["מני", "הא", "אילימא", "ר\"א", "אימא", "סיפא", "העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אין", "חייב", "אלא", "אחת", "ואי", "ר\"א", "חייב", "על", "כל", "ולדי", "מלאכות", "כמלאכות"]
def context16bp9 : List String := ["אמר", "ליה", "אביי", "לעולם", "אימא", "לך", "זדון", "שבת", "ושגגת", "מלאכות", "פשיטא", "ליה", "לר\"ע", "דשבתות", "לאו", "כגופין", "דמיין", "ושגגת", "שבת", "וזדון", "מלאכות", "הוא", "דבעי", "מיניה", "דימים", "שבינתיים", "מי", "הויין", "ידיעה", "לחלק", "או", "לא"]
def context16bp11 : List String := ["רב", "חסדא", "אמר", "זדון", "שבת", "ושגגת", "מלאכות", "אפילו", "ר\"ע", "ס\"ל", "דכגופין", "דמיין", "וכי", "בעי", "מיניה", "שגגת", "שבת", "וזדון", "מלאכות", "הוא", "דבעי", "מיניה", "דימים", "שבינתיים", "אי", "הויין", "ידיעה", "לחלק"]
def context16bp10 : List String := ["ופשיט", "ליה", "דימים", "שבינתיים", "לחלק", "וקביל", "מיניה", "ופשט", "ליה", "ולדי", "מלאכות", "כמלאכות", "דמיין", "ולא", "קביל", "מיניה"]
def words : List String := paragraph8 ++ paragraph12 ++ paragraph13

def accepted (asksAboutDays derivativeQuestion : Bool) :=
  asksAboutDays && !derivativeQuestion
def offerings (divides : Bool) (occasions : Nat) :=
  if divides then occasions else min occasions 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context16bp3.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-akiva» then decide ((context16bp7.drop 2).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context16bp6.drop 3).take 1 = ["ר\"א"]) else
  if p = «abaye» then decide ((context16bp9.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rav-chisda» then decide ((context16bp11.drop 0).take 3 = ["רב", "חסדא", "אמר"]) else
  false

theorem twoRejections (q : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["אי", "כגופין", "דמיין"] ∧
     (words.drop 17).take 4 = ["ותרוייהו", "לא", "קביל", "מיניה"]) ∧
    (accepted false q = false ∧ (accepted true q ≠ accepted false q ↔ q = false)) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem intervals (n : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context16bp10.drop 2).take 5 = ["דימים", "שבינתיים", "לחלק", "וקביל", "מיניה"] ∧
     (words.drop 23).take 7 = ["ימים", "שבינתיים", "הויין", "ידיעה", "לחלק", "וקביל", "מיניה"]) ∧
    (offerings true n ≠ offerings false n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [offerings] <;> omega

theorem derivatives (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 7 = ["דולדי", "מלאכות", "כמלאכות", "דמיין", "ולא", "קביל", "מיניה"]) ∧
    (accepted d true = false ∧ (accepted d true ≠ accepted d false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhichShabbatAnswerWasAccepted
