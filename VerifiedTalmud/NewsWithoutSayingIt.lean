import VerifiedTalmud.Catalog
/-! 3b:13–14. The flags record an explicit statement and a visible sign. Rav Kahana, whose death is reported, has several namesakes and is not modeled. The flag records that the answer names the same grain as the question. Yoḥanan Ḥakuka’a, who gives the reply, has no catalog entry. -/
namespace Talmud.NewsWithoutSayingIt
open Catalog

def paragraph13 : List String := ["רב", "כהנא", "חלש", "שדרוה", "רבנן", "לר'", "יהושע", "בריה", "דרב", "אידי", "אמרו", "ליה", "זיל", "בדוק", "מאי", "דיניה", "אתא", "אשכחיה", "דנח", "נפשיה", "קרעיה", "ללבושיה", "ואהדריה", "לקרעיה", "לאחוריה", "ובכי", "ואתי", "אמרו", "ליה", "נח", "נפשיה", "אמר", "להו", "אנא", "לא", "קאמינא", "(משלי", "י,", "יח)", "ומוציא", "דבה", "הוא", "כסיל"]
def paragraph14 : List String := ["יוחנן", "חקוקאה", "נפק", "לקרייתא", "כי", "אתא", "אמרו", "ליה", "חיטין", "נעשו", "יפות", "אמר", "להם", "שעורים", "נעשו", "יפות", "אמרו", "ליה", "צא", "ובשר", "לסוסים", "ולחמורים", "דכתיב", "(מלכים", "א", "ה,", "ח)", "השעורים", "והתבן", "לסוסים", "ולרכש", "מאי", "הוי", "ליה", "למימר", "אשתקד", "נעשו", "חיטין", "יפות", "אי", "נמי", "עדשים", "נעשו", "יפות:"]

def words : List String := paragraph13 ++ paragraph14
abbrev conveyed (spoke sign : Bool) := spoke || sign
abbrev onTopic (sameGrain : Bool) := sameGrain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-idi» then decide ((words.drop 6).take 4 = ["יהושע", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-idi» = true ∧
     (words.drop 20).take 5 = ["קרעיה", "ללבושיה", "ואהדריה", "לקרעיה", "לאחוריה"]) ∧
    (conveyed false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yehoshua-b-idi» = true ∧
     (words.drop 51).take 8 = ["חיטין", "נעשו", "יפות", "אמר", "להם", "שעורים", "נעשו", "יפות"]) ∧
    (onTopic g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NewsWithoutSayingIt
