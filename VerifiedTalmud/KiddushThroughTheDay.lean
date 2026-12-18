import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 105a:8–10. The flags record whether kiddush was missed at night and whether it is recited later that day. By analogy with havdala through the week, a missed kiddush may be made up throughout the day. The flags record whether kiddush was missed at night and whether a makeup is allowed. A kiddush by day arises only through a missed night, and the teaching lists only the regular case of one who recited at night. -/
namespace Talmud.KiddushThroughTheDay
open Catalog

def paragraph8 : List String := ["בעא", "מיניה", "רבינא", "מרב", "נחמן", "בר", "יצחק", "מי", "שלא", "קידש", "בערב", "שבת", "מהו", "שיקדש", "והולך", "כל", "היום", "כולו", "א\"ל", "מדאמרי", "בני", "רבי", "חייא", "מי", "שלא", "הבדיל", "במוצאי", "שבת", "מבדיל", "והולך", "כל", "השבת", "כולו", "הכא", "נמי", "מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו"]
def paragraph9 : List String := ["איתיביה", "לילי", "שבת", "ולילי", "יום", "טוב", "יש", "בהן", "קדושה", "על", "הכוס", "ויש", "בהן", "הזכרה", "בברכת", "המזון", "שבת", "ויום", "טוב", "אין", "בהם", "קדושה", "על", "הכוס", "ויש", "בהן", "הזכרה", "בברכת", "המזון"]
def paragraph10 : List String := ["ואי", "סלקא", "דעתך", "מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו", "שבת", "ויום", "טוב", "נמי", "משכחת", "להו", "דיש", "בהן", "קדושה", "על", "הכוס", "דאי", "לא", "קידש", "מאורתא", "מקדש", "למחר", "אמר", "ליה", "דאי", "לא", "קתני"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mayRecite (missedAtNight laterThatDay : Bool) := !missedAtNight || laterThatDay
abbrev dayKiddushTaught (missedAtNight makeupAllowed : Bool) := missedAtNight && makeupAllowed

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 3).take 4 = ["מרב", "נחמן", "בר", "יצחק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «sons-of-hiyya-menachot» then decide ((paragraph8.drop 20).take 3 = ["בני", "רבי", "חייא"]) else
  false

theorem textualCase (l : Bool) :
    (participant «sons-of-hiyya-menachot» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 35).take 10 = ["מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו"]) ∧
    (mayRecite true l = l ∧ mayRecite false l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m a : Bool) :
    (participant «sons-of-hiyya-menachot» = true) ∧
    ((inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 104).take 5 = ["אמר", "ליה", "דאי", "לא", "קתני"]) ∧
    (dayKiddushTaught m a = true ↔ m = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.KiddushThroughTheDay
