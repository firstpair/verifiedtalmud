import VerifiedTalmud.Catalog
/-! 47a:3. Rav Huna reports Rav at 47a:2. The argument in paragraph 3 presumes lost work without compensation and only two possible owners. Rav Ahai at 47a:4 suggests compensation or scheduling outside work time. Test the loss premise of paragraph 3. -/
namespace Talmud.LostWorkAtTheWeddingCanopy
open Catalog

def words : List String := ["מסתברא", "דאביה", "הוו", "דאי", "ס\"ד", "מעשה", "ידיה", "לאו", "דאביה", "אלא", "הא", "דזכי", "ליה", "רחמנא", "לאב", "למימסרה", "לחופה", "היכי", "מצי", "מסר", "לה", "הא", "קמבטל", "לה", "ממעשה", "ידיה"]

def context47ap2 : List String := ["במעשה", "ידיה:", "מנלן", "דאמר", "רב", "הונא", "אמר", "רב", "מנין", "שמעשה", "הבת", "לאב", "שנאמר", "(שמות", "כא,", "ז)", "וכי", "ימכור", "איש", "את", "בתו", "לאמה", "מה", "אמה", "מעשה", "ידיה", "לרבה", "אף", "בת", "מעשה", "ידיה", "לאביה", "ואימא", "הני", "מילי", "קטנה", "דמצי", "מזבן", "לה", "אבל", "נערה", "דלא", "מצי", "מזבן", "לה", "מעשה", "ידיה", "דידה", "הוו"]
def context47ap4 : List String := ["פריך", "רב", "אחאי", "אימא", "דיהיב", "לה", "שכר", "פקעתה", "אי", "נמי", "דמסר", "לה", "בליליא", "אי", "נמי", "דמסר", "לה", "בשבתות", "וימים", "טובים"]
abbrev objection2059 (daughter loses compensated : Bool) := daughter && loses && !compensated
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context47ap2.drop 4).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((context47ap2.drop 7).take 1 = ["רב"]) else
  if p = «rav-achai» then decide ((context47ap4.drop 1).take 2 = ["רב", "אחאי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-achai» = true ∧
     (words.drop 17).take 9 = ["היכי", "מצי", "מסר", "לה", "הא", "קמבטל", "לה", "ממעשה", "ידיה"]) ∧
    (objection2059 d true false = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-achai» = true ∧
     (words.drop 21).take 5 = ["הא", "קמבטל", "לה", "ממעשה", "ידיה"]) ∧
    (objection2059 true l c = false ↔ l = false ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases c <;> decide

end Talmud.LostWorkAtTheWeddingCanopy
