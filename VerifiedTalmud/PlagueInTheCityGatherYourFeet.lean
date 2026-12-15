import VerifiedTalmud.Catalog
/-! 60b:2–3. Flags: there is plague in the city, it is daytime; with plague one gathers his feet. The second verse, “enter into your chambers”, teaches that even by day one stays in. -/
namespace Talmud.PlagueInTheCityGatherYourFeet
open Catalog

def paragraph2 : List String := ["ת\"ר", "דבר", "בעיר", "כנס", "רגליך", "שנאמר", "ואתם", "לא", "תצאו", "איש", "מפתח", "ביתו", "עד", "בקר", "ואומר", "(ישעיהו", "כו,", "כ)", "לך", "עמי", "בא", "בחדריך", "וסגור", "דלתיך", "בעדך", "ואומר", "(דברים", "לב,", "כה)", "מחוץ", "תשכל", "חרב", "ומחדרים", "אימה"]
def paragraph3 : List String := ["מאי", "ואומר", "וכי", "תימא", "ה\"מ", "בליליא", "אבל", "ביממא", "לא", "תא", "שמע", "לך", "עמי", "בא", "בחדריך", "וסגור", "דלתיך"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayGoOut (plague daytime : Bool) : Bool := !plague

theorem textualCase (a b : Bool) :
    ((words.drop 1).take 4 = ["דבר", "בעיר", "כנס", "רגליך"]) ∧
    (mayGoOut a b = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 36).take 7 = ["וכי", "תימא", "ה\"מ", "בליליא", "אבל", "ביממא", "לא"]) ∧
    (mayGoOut true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PlagueInTheCityGatherYourFeet
