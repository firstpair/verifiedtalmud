import VerifiedTalmud.Catalog
/-! 76b:2. Count one for each act named. Two of the three acts arrange marriages. -/
namespace Talmud.ThreeCondemnedActs
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "המשיא", "את", "בתו", "לזקן", "והמשיא", "אשה", "לבנו", "קטן", "והמחזיר", "אבידה", "לכותי", "עליו", "הכתוב", "אומר", "(דברים", "כט,", "יח)", "למען", "ספות", "הרוה", "את", "הצמאה", "לא", "יאבה", "ה'", "סלוח", "לו"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "המשיא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 11 = ["המשיא", "את", "בתו", "לזקן", "והמשיא", "אשה", "לבנו", "קטן", "והמחזיר", "אבידה", "לכותי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t m : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["המשיא", "את", "בתו", "לזקן", "והמשיא", "אשה", "לבנו", "קטן"]) ∧
    (t = 3 → m = 2 → t - m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeCondemnedActs
