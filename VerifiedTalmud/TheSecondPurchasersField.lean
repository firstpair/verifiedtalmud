import VerifiedTalmud.Catalog
/-! 92a:8–10. Rabba’s example uses three placeholder names. The original debtor sold every field to the first buyer, who resold one to the second. Assume no comparable middle-grade field remains. The choice of recovery concerns only the middle grade. Include the next line. Where the second buyer left a comparable field with the first, he can direct collection there. This changes the answer exactly in the otherwise reachable grade. -/
namespace Talmud.TheSecondPurchasersField
open Catalog

def paragraph8 : List String := ["אמר", "רבה", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "וחזר", "שמעון", "ומכר", "שדה", "אחת", "ללוי", "ואתא", "בעל", "חוב", "דראובן", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]
def paragraph9 : List String := ["ולא", "אמרן", "אלא", "דזבנה", "בינונית", "אבל", "זבנה", "עידית", "וזבורית", "מצי", "אמר", "ליה", "להכי", "טרחי", "וזביני", "ארעא", "דלא", "חזיא", "לך"]
def paragraph10 : List String := ["ובינונית", "נמי", "לא", "אמרן", "אלא", "דלא", "שבק", "בינונית", "דכוותה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
def context92ap8 : List String := ["אמר", "רבה", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "וחזר", "שמעון", "ומכר", "שדה", "אחת", "ללוי", "ואתא", "בעל", "חוב", "דראובן", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]
def context92bp1 : List String := ["אבל", "שבק", "בינונית", "דכוותה", "מצי", "א\"ל", "הנחתי", "לך", "מקום", "לגבות", "הימנו"]
inductive Grade where
  | best | middle | worst
  deriving DecidableEq
def mayReach (grade : Grade) (equalLeft : Bool) :=
  grade == .middle && !equalLeft
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context92ap8.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (g : Grade) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 5 = ["ראובן", "שמכר", "כל", "שדותיו", "לשמעון"] ∧
     (words.drop 17).take 6 = ["רצה", "מזה", "גובה", "רצה", "מזה", "גובה"] ∧
     (words.drop 26).take 2 = ["דזבנה", "בינונית"] ∧
     (words.drop 30).take 2 = ["עידית", "וזבורית"]) ∧
    (mayReach g false = true ↔ g = .middle) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Grade) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 47).take 4 = ["דלא", "שבק", "בינונית", "דכוותה"]) ∧
    (((context92bp1.drop 6).take 5 = ["הנחתי", "לך", "מקום", "לגבות", "הימנו"]) ∧ (mayReach g true ≠ mayReach g false ↔ g = .middle)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheSecondPurchasersField
