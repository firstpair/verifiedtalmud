import VerifiedTalmud.Catalog
/-! 143a:2. Restrict this test to the distinction Rava draws between utensils and their fragments. It does not cover ordinary firewood or the separate question of selecting a poker. For objects originally classed as utensils, disagreement on eligibility is equivalent to disagreement on breakage. -/
namespace Talmud.RavaBrokenPoker
open Catalog

def words : List String := ["הכי", "נמי", "מסתברא", "דרבא", "כר'", "יהודה", "סבירא", "ליה", "דדרש", "רבא", "אשה", "לא", "תכנס", "לבית", "העצים", "ליטול", "מהן", "אוד", "ואוד", "שנשבר", "אסור", "להסיקו", "ביום", "טוב", "לפי", "שמסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים", "שמע", "מינה:"]

abbrev fuelClass (utensil broken : Bool) := utensil = true ∧ broken = false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  false

theorem textualCase (u beforeBreak afterBreak : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 4 = ["ואוד", "שנשבר", "אסור", "להסיקו"] ∧
     (words.drop 25).take 6 = ["שמסיקין", "בכלים", "ואין", "מסיקין", "בשברי", "כלים"]) ∧
    ((fuelClass u beforeBreak ∧ ¬ fuelClass u afterBreak) ↔ u = true ∧ beforeBreak = false ∧ afterBreak = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases beforeBreak <;> cases afterBreak <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["דרבא", "כר'", "יהודה"] ∧
     (words.drop 22).take 5 = ["ביום", "טוב", "לפי", "שמסיקין", "בכלים"] ∧
     (words.drop 27).take 4 = ["ואין", "מסיקין", "בשברי", "כלים"]) ∧
    ((fuelClass true a ↔ fuelClass true b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavaBrokenPoker
