import VerifiedTalmud.Catalog
/-! 17b:13–15. Abaye’s tradition. The first flag marks a dough already begun, the second an eaten eruv. The first flag takes Beit Hillel’s view, the second a vessel. Beit Shammai immerse all before Shabbat; Beit Hillel let a person immerse on Shabbat. -/
namespace Talmud.ImmersingPersonOnShabbatBeforeFestival
open Catalog

def paragraph13 : List String := ["אכלו", "או", "שאבד", "הרי", "זה", "לא", "יבשל", "עליו", "וכו':", "אמר", "אביי", "נקטינן", "התחיל", "בעיסתו", "ונאכל", "עירובו", "גומר:"]
def paragraph14 : List String := ["מתני׳", "חל", "להיות", "אחר", "השבת", "בית", "שמאי", "אומרים", "מטבילין", "את", "הכל", "מלפני", "השבת", "וב\"ה", "אומרים", "כלים", "מלפני", "השבת", "ואדם", "בשבת"]
def paragraph15 : List String := ["ושוין", "שמשיקין", "את", "המים", "בכלי", "אבן", "לטהרן", "אבל", "לא", "מטבילין", "ומטבילין", "מגב", "לגב", "ומחבורה", "לחבורה:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayFinish (begunDough erubEaten : Bool) := begunDough || !erubEaten
abbrev immerseOnShabbat (hillel isVessel : Bool) := hillel && !isVessel

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 4 = ["התחיל", "בעיסתו", "ונאכל", "עירובו"]) ∧
    (mayFinish true e = true ∧ mayFinish false true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 5 = ["כלים", "מלפני", "השבת", "ואדם", "בשבת"]) ∧
    (immerseOnShabbat false v = false ∧ immerseOnShabbat true v = !v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ImmersingPersonOnShabbatBeforeFestival
