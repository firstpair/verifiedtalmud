import VerifiedTalmud.Catalog
/-! 15b:7–8. Rabbi Levi says that when she reached the house of idols the Divine Presence left her, and she asked whether God judges the unwitting as the intentional and the coerced as the willing; the definition lists her suggestions in order. Her last suggestion is that she called Haman a dog; she then called him a lion instead. -/
namespace Talmud.EstherInTheHouseOfIdols
open Catalog

def paragraph7 : List String := ["ותעמד", "בחצר", "בית", "המלך", "הפנימית", "א\"ר", "לוי", "כיון", "שהגיעה", "לבית", "הצלמים", "נסתלקה", "הימנה", "שכינה", "אמרה", "(תהלים", "כב,", "ב)", "אלי", "אלי", "למה", "עזבתני", "שמא", "אתה", "דן", "על", "שוגג", "כמזיד", "ועל", "אונס", "כרצון"]
def paragraph8 : List String := ["או", "שמא", "על", "שקראתיו", "כלב", "שנאמר", "(תהלים", "כב,", "כא)", "הצילה", "מחרב", "נפשי", "מיד", "כלב", "יחידתי", "חזרה", "וקראתו", "אריה", "שנאמר", "(תהלים", "כב,", "כב)", "הושיעני", "מפי", "אריה"]

def words : List String := paragraph7 ++ paragraph8
abbrev esthersReasons : List String := ["שוגג כמזיד", "אונס כרצון", "כלב"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 6).take 2 = ["לוי", "כיון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 22).take 9 = ["שמא", "אתה", "דן", "על", "שוגג", "כמזיד", "ועל", "אונס", "כרצון"]) ∧
    (esthersReasons.take 2 = ["שוגג כמזיד", "אונס כרצון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 31).take 5 = ["או", "שמא", "על", "שקראתיו", "כלב"]) ∧
    (esthersReasons.length = 3 ∧ esthersReasons.getLast? = some "כלב") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EstherInTheHouseOfIdols
