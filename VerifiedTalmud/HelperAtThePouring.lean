import VerifiedTalmud.Catalog
/-! 72b:8. The flags record that the other person helps and that the wine comes by his force. Rava’s instruction removes the first condition. -/
namespace Talmud.HelperAtThePouring
open Catalog

def words : List String := ["אמר", "להו", "רב", "חסדא", "להנהו", "סביתא", "כי", "כייליתו", "חמרא", "לעובדי", "כוכבים", "קטפי", "קטופי", "אי", "נמי", "נפצי", "נפוצי", "אמר", "להו", "רבא", "להנהו", "שפוכאי", "כי", "שפכיתו", "חמרא", "לא", "ליקרב", "עובד", "כוכבים", "לסייע", "בהדייכו", "דלמא", "משתליתו", "ושדיתו", "ליה", "עליה", "וקאתי", "מכחו", "ואסיר"]

abbrev forbidden (helps fromHisForce : Bool) := helps && fromHisForce

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 1 = ["חסדא"]) else
  if p = «rava» then decide ((words.drop 19).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 8 = ["דלמא", "משתליתו", "ושדיתו", "ליה", "עליה", "וקאתי", "מכחו", "ואסיר"]) ∧
    (forbidden true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["לא", "ליקרב", "עובד", "כוכבים", "לסייע", "בהדייכו"]) ∧
    (forbidden false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HelperAtThePouring
