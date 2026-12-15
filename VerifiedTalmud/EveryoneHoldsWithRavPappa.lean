import VerifiedTalmud.Catalog
/-! 47b:15. The first flag says one side accepts it, the second that the other side does; on this answer both accept Rav Pappa’s statement. The first flag says one side accepts it, the second that the other side does; the dispute is about Shmuel’s statement, so exactly one side accepts it. -/
namespace Talmud.EveryoneHoldsWithRavPappa
open Catalog

def words : List String := ["ואיבעית", "אימא", "דכולי", "עלמא", "אית", "להו", "דרב", "פפא", "והכא", "בדשמואל", "קמיפלגי", "דאמר", "שמואל"]

abbrev accepted (p : Person) (sideA sideB : Bool) : Bool := if p = «rav-pappa» then sideA && sideB else sideA != sideB

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 1 = ["פפא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["דכולי", "עלמא", "אית", "להו", "דרב", "פפא"]) ∧
    (accepted «rav-pappa» a b = (a && b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["והכא", "בדשמואל", "קמיפלגי"]) ∧
    (accepted «shmuel-(amora)» a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EveryoneHoldsWithRavPappa
