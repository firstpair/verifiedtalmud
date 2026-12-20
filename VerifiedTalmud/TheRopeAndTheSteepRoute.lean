import VerifiedTalmud.Catalog
/-! 22b:7. For the specified mound in Raḥava’s question, Rava answers on Rabbi Yehuda’s view even where a rope is needed. Represent the rope case as difficult and retain actual public passage as a premise. Take the named ascent as the second example of difficult use. An ease condition matters only on a difficult route actually traversed by the public. The Rabbis’ view on the barriers was set aside earlier. -/
namespace Talmud.TheRopeAndTheSteepRoute
open Catalog

def words : List String := ["ואפי'", "עולין", "לו", "בחבל", "א\"ל", "אין", "ואפילו", "במעלות", "בית", "מרון", "א\"ל", "אין"]
def context22bp4 : List String := ["בעא", "מיניה", "רחבה", "מרבא", "תל", "המתלקט", "עשרה", "מתוך", "ארבע", "ורבים", "בוקעין", "בו", "חייבין", "עליו", "משום", "רה\"ר", "או", "אין", "חייבין", "עליו"]
def context22bp6 : List String := ["כי", "תיבעי", "לך", "אליבא", "דר'", "יהודה", "מאי", "התם", "הוא", "דניחא", "תשמישתיה", "הכא", "הוא", "דלא", "ניחא", "תשמישתיה", "לא", "אתו", "רבים", "ומבטלי", "מחיצתא", "או", "דילמא", "לא", "שנא", "א\"ל", "חייבין"]
def context22bp5 : List String := ["אליבא", "דרבנן", "לא", "תיבעי", "לך", "השתא", "ומה", "התם", "דניחא", "תשמישתיה", "אמרי", "רבנן", "לא", "אתו", "רבים", "ומבטלי", "לה", "מחיצתא", "הכא", "דלא", "ניחא", "תשמישתיה", "לא", "כל", "שכן"]


def publicWay (crossed requireEase easy : Bool) := crossed && (!requireEase || easy)

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((context22bp4.drop 2).take 1 = ["רחבה"]) else
  if p = «rava» then decide ((context22bp4.drop 3).take 1 = ["מרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context22bp6.drop 5).take 2 = ["יהודה", "מאי"]) else
  false

theorem rope (c : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["ואפי'", "עולין", "לו", "בחבל", "א\"ל", "אין"]) ∧
    (publicWay c false false = c ∧ publicWay c true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem meron (c easy : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context22bp5.drop 12).take 6 = ["לא", "אתו", "רבים", "ומבטלי", "לה", "מחיצתא"] ∧
     (words.drop 6).take 6 = ["ואפילו", "במעלות", "בית", "מרון", "א\"ל", "אין"]) ∧
    (publicWay c false easy ≠ publicWay c true easy ↔ c = true ∧ easy = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases easy <;> decide

end Talmud.TheRopeAndTheSteepRoute
