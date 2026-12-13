import VerifiedTalmud.Catalog
/-! 127b:7. Figs dried on the tree. The two questions concern food impurity and picking on Shabbat. -/
namespace Talmud.DriedFigsTwoLaws
open Catalog

def words : List String := ["מסייע", "ליה", "לרב", "חייא", "בר", "אשי", "דאמר", "רב", "חייא", "בר", "אשי", "אמר", "שמואל", "תאנים", "שצמקו", "באיביהן", "מטמאות", "טומאת", "אוכלין", "והתולש", "מהן", "בשבת", "חייב", "חטאת"]

def named (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 1 = ["שמואל"]) else
  false
def treatedAttached (sabbath : Bool) := sabbath

theorem separate (a b : Bool) :
    named «shmuel-(amora)» = true ∧
    (words.drop 13).take 3 = ["תאנים", "שצמקו", "באיביהן"] ∧
    (words.drop 16).take 3 = ["מטמאות", "טומאת", "אוכלין"] ∧
    (words.drop 19).take 5 = ["והתולש", "מהן", "בשבת", "חייב", "חטאת"] ∧
    (treatedAttached a = treatedAttached b ↔ a = b) := by
  cases a <;> cases b <;> decide

theorem uniform (a : Bool) :
    named «shmuel-(amora)» = true ∧
    (words.drop 16).take 8 = ["מטמאות", "טומאת", "אוכלין", "והתולש", "מהן", "בשבת", "חייב", "חטאת"] ∧
    (¬ (a = treatedAttached true ∧ a = treatedAttached false)) := by
  cases a <;> decide

end Talmud.DriedFigsTwoLaws
