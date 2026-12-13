import VerifiedTalmud.Catalog
/-! 30a:8. Rabbi Ḥiyya bar Abba teaches the child before eating and Rabbah bar Rav Huna first brings the child to the study hall. A schedule meeting both examples places food after the later of those two events. In discrete time, the first meal slot satisfying both examples is the one immediately following the later event. This combines the accounts without treating either as a universal rule. -/
namespace Talmud.HiyyaAndRabbahBeforeBreakfast
open Catalog

def words : List String := ["רבי", "חייא", "בר", "אבא", "אשכחיה", "לריב\"ל", "דשדי", "דיסנא", "ארישיה", "וקא", "ממטי", "ליה", "לינוקא", "לבי", "כנישתא", "א\"ל", "מאי", "כולי", "האי", "א\"ל", "מי", "זוטר", "מאי", "דכתיב", "והודעתם", "לבניך", "וסמיך", "ליה", "יום", "אשר", "עמדת", "לפני", "ה'", "אלהיך", "בחורב", "מכאן", "ואילך", "רבי", "חייא", "בר", "אבא", "לא", "טעים", "אומצא", "עד", "דמקרי", "לינוקא", "ומוספיה", "רבה", "בר", "רב", "הונא", "לא", "טעים", "אומצא", "עד", "דמייתי", "לינוקא", "לבית", "מדרשא"]

def firstMeal (lesson arrival food : Nat) := lesson < food ∧ arrival < food

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 1 = ["לריב\"ל"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 48).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (l a f : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 41).take 7 = ["לא", "טעים", "אומצא", "עד", "דמקרי", "לינוקא", "ומוספיה"] ∧
     (words.drop 52).take 8 = ["לא", "טעים", "אומצא", "עד", "דמייתי", "לינוקא", "לבית", "מדרשא"]) ∧
    (firstMeal l a f ↔ max l a < f) := by
  refine ⟨by decide, ?_⟩
  unfold firstMeal
  omega

theorem consequence (l a f : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 35).take 6 = ["מכאן", "ואילך", "רבי", "חייא", "בר", "אבא"] ∧
     (words.drop 48).take 7 = ["רבה", "בר", "רב", "הונא", "לא", "טעים", "אומצא"]) ∧
    (firstMeal l a (max l a + 1) ∧ (firstMeal l a f → max l a + 1 ≤ f)) := by
  refine ⟨by decide, ?_⟩
  unfold firstMeal
  omega

end Talmud.HiyyaAndRabbahBeforeBreakfast
