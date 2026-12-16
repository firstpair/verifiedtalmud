import VerifiedTalmud.Catalog
/-! 61a:17. For incitement to worship the speaker himself, the first reading credits the reply as sincere. It distinguishes assent from silence. The second reading discounts the reply. With all other facts fixed the disagreement appears precisely when an affirmative reply was given. -/
namespace Talmud.SincereAssentToTheInciter
open Catalog

def words : List String := ["במאי", "קמיפלגי", "במסית", "לעצמו", "ואמרי", "ליה", "אין", "קמפלגי", "מר", "סבר", "מסית", "לעצמו", "שמעי", "ליה", "ואין", "דקאמרי", "ליה", "קושטא", "הוא", "ומ\"ס", "מסית", "לעצמו", "לא", "שמעי", "ליה", "מימר", "אמרי"]

abbrev assent227 (trust yes : Bool) := trust && yes

theorem textualCase  :
    ((words.drop 2).take 5 = ["במסית", "לעצמו", "ואמרי", "ליה", "אין"] ∧
     (words.drop 12).take 7 = ["שמעי", "ליה", "ואין", "דקאמרי", "ליה", "קושטא", "הוא"]) ∧
    (assent227 true true = true ∧ assent227 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    ((words.drop 20).take 5 = ["מסית", "לעצמו", "לא", "שמעי", "ליה"]) ∧
    (assent227 true y ≠ assent227 false y ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SincereAssentToTheInciter
