import VerifiedTalmud.Catalog
/-! 29b:3. One may not break bread for guests unless he eats with them, but he may for his own household to educate them. The first flag marks eating with them, the second the household. For hallel and the Scroll of Esther he may discharge others even after fulfilling his own obligation. The first flag marks that he has fulfilled it, the second hallel or the Megillah. -/
namespace Talmud.BreakingBreadForGuestsAndHousehold
open Catalog

def words : List String := ["ת\"ר", "לא", "יפרוס", "אדם", "פרוסה", "לאורחין", "אלא", "אם", "כן", "אוכל", "עמהם", "אבל", "פורס", "הוא", "לבניו", "ולבני", "ביתו", "כדי", "לחנכן", "במצות", "ובהלל", "ובמגילה", "אף", "על", "פי", "שיצא", "מוציא:"]

abbrev mayBreak (eatsWith household : Bool) : Bool := eatsWith || household
abbrev mayDischarge (fulfilled hallelOrMegillah : Bool) : Bool := !fulfilled || hallelOrMegillah

theorem textualCase (h : Bool) :
    ((words.drop 1).take 10 = ["לא", "יפרוס", "אדם", "פרוסה", "לאורחין", "אלא", "אם", "כן", "אוכל", "עמהם"]) ∧
    (mayBreak false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    ((words.drop 20).take 7 = ["ובהלל", "ובמגילה", "אף", "על", "פי", "שיצא", "מוציא:"]) ∧
    (mayDischarge true m = m ∧ mayDischarge false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BreakingBreadForGuestsAndHousehold
