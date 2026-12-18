import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60a:10–11. The flags mark houses that can join the eiruv by way of the roofs and his later retraction. Unlike Meḥoza, these houses cannot join by the roofs, so he first says to make windows. With the same flags: he retracts again, since the straw storehouse of Mar bar Pofidata of Pumbedita served as the part excluded from the city’s eiruv. -/
namespace Talmud.WindowsForTheCityEruvRetracted
open Catalog

def paragraph10 : List String := ["הדר", "אמר", "לא", "דמי", "התם", "אי", "בעי", "לערובי", "דרך", "גגות", "והני", "לא", "מערבי", "הילכך", "נעבדן", "כווי"]
def paragraph11 : List String := ["הדר", "אמר", "כווי", "נמי", "לא", "בעי", "דההוא", "בי", "תיבנא", "דהו\"ל", "למר", "בר", "פופידתא", "מפומבדיתא", "ושויה", "שיור", "לפומבדיתא"]

def words : List String := paragraph10 ++ paragraph11
abbrev windowsRequired (canJoinByRoofs retracted : Bool) := !canJoinByRoofs && !retracted


def participant (p : Person) : Bool :=
  if p = «mar-b-pofidata» then decide ((paragraph11.drop 10).take 3 = ["למר", "בר", "פופידתא"]) else
  false

theorem textualCase (r : Bool) :
    (participant «mar-b-pofidata» = true) ∧
    (((words.drop 5).take 11 = ["אי", "בעי", "לערובי", "דרך", "גגות", "והני", "לא", "מערבי", "הילכך", "נעבדן", "כווי"]) ∧
    (windowsRequired false false = true ∧ windowsRequired true r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (participant «mar-b-pofidata» = true) ∧
    (((words.drop 16).take 6 = ["הדר", "אמר", "כווי", "נמי", "לא", "בעי"]) ∧
    (windowsRequired c true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WindowsForTheCityEruvRetracted
