import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:9. Compare the ordinary assignment and the specified transfer to a husband. The flag records an attempted waiver by the original holder. Restrict to the two transactions in the report with the attempt given. No other barriers are considered. -/
namespace Talmud.ShmuelDebtWaiverException
open Catalog

def words : List String := ["א\"ל", "רבא", "לבריה", "דרב", "חייא", "בר", "אבין", "תא", "אימא", "לך", "מילתא", "מעליותא", "דהוה", "אמר", "אבוך", "הא", "דאמר", "שמואל", "המוכר", "שטר", "חוב", "לחבירו", "וחזר", "ומחלו", "מחול", "ואפילו", "יורש", "מוחל", "מודה", "שמואל", "במכנסת", "שטר", "חוב", "לבעלה", "וחזרה", "ומחלתו", "שאינו", "מחול", "מפני", "שידו", "כידה:"]

abbrev effective (husband waived : Bool) := husband = false ∧ waived = true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 17).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 3).take 4 = ["דרב", "חייא", "בר", "אבין"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rav-hiyya-b-avin» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 7 = ["המוכר", "שטר", "חוב", "לחבירו", "וחזר", "ומחלו", "מחול"] ∧
     (words.drop 28).take 6 = ["מודה", "שמואל", "במכנסת", "שטר", "חוב", "לבעלה"]) ∧
    ((effective false w ∧ ¬ effective true w) ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    (participant «rav-hiyya-b-avin» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 4 = ["וחזרה", "ומחלתו", "שאינו", "מחול"] ∧
     (words.drop 38).take 3 = ["מפני", "שידו", "כידה:"]) ∧
    (¬ effective h true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShmuelDebtWaiverException
