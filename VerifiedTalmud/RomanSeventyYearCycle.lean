import VerifiedTalmud.Catalog
/-! 11b:3. Take a reported celebration as year zero. Each succeeding index adds exactly seventy years, independent of the starting index. For this periodic model, at most one completed cycle count leaves a remainder under seventy. The passage provides no absolute starting date. -/
namespace Talmud.RomanSeventyYearCycle
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "עוד", "אחרת", "יש", "[להם]", "ברומי", "אחת", "לשבעים", "שנה", "מביאין", "אדם", "שלם", "ומרכיבין", "אותו", "על", "אדם", "חיגר", "ומלבישין", "אותו", "בגדי", "אדם", "הראשון", "ומניחין", "לו", "בראשו", "קרקיפלו", "של", "רבי", "ישמעאל"]

def recurrence (index : Nat) := 70 * index

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «adam» then decide ((words.drop 24).take 2 = ["אדם", "הראשון"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 31).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «adam» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 4 = ["ברומי", "אחת", "לשבעים", "שנה"] ∧
     (words.drop 23).take 3 = ["בגדי", "אדם", "הראשון"]) ∧
    (recurrence (n+1) - recurrence n = 70) := by
  refine ⟨by decide, ?_⟩
  unfold recurrence
  omega

theorem consequence (a b m n : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «adam» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 3 = ["אחת", "לשבעים", "שנה"] ∧
     (words.drop 30).take 3 = ["של", "רבי", "ישמעאל"]) ∧
    (a < 70 → b < 70 → recurrence m + a = recurrence n + b → m = n ∧ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold recurrence
  omega

end Talmud.RomanSeventyYearCycle
