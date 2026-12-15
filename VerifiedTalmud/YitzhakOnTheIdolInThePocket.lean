import VerifiedTalmud.Catalog
/-! 63b:12–13. Read not “its glory” but “its heaviness”: the idol became a burden. The first flag is that he remembered the idol; the second that he carried its image. Each one made an image of what he feared and kept it in his pocket, taking it out to embrace it when he remembered it. The first flag is that he remembered the idol; the second that he carried its image. -/
namespace Talmud.YitzhakOnTheIdolInThePocket
open Catalog

def paragraph12 : List String := ["וכתיב", "(הושע", "י,", "ה)", "דברו", "לעגלות", "בית", "און", "יגורו", "שכן", "שומרון", "כי", "אבל", "עליו", "עמו", "וכמריו", "עליו", "יגילו", "על", "כבודו", "כי", "גלה", "ממנו", "אל", "תקרי", "כבודו", "אלא", "כבידו"]
def paragraph13 : List String := ["אמר", "רבי", "יצחק", "מאי", "דכתיב", "(הושע", "יג,", "ב)", "ועתה", "יוסיפו", "לחטא", "ויעשו", "להם", "מסכה", "מכספם", "כתבונם", "עצבים", "וגו'", "מאי", "כתבונם", "עצבים", "מלמד", "שכל", "אחד", "ואחד", "עשה", "דמות", "יראתו", "ומניחה", "בכיסו", "בשעה", "שזוכרה", "מוציאה", "מתוך", "חיקו", "ומחבקה", "ומנשקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev kissesIdol (remembers carried : Bool) : Bool := remembers && carried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 29).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 23).take 5 = ["אל", "תקרי", "כבודו", "אלא", "כבידו"]) ∧
    (kissesIdol r false = false ∧ kissesIdol true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 49).take 9 = ["מלמד", "שכל", "אחד", "ואחד", "עשה", "דמות", "יראתו", "ומניחה", "בכיסו"]) ∧
    (kissesIdol true c = c ∧ kissesIdol false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.YitzhakOnTheIdolInThePocket
