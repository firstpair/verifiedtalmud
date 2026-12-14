import VerifiedTalmud.Catalog
/-! 44a:9–10. Rabbi Yehuda forbids only the lamp that was lit on that Shabbat. Rabbi Zeira’s statement is then restated to agree. Rav Yehuda reports the ruling in the name of Rav, whose name is abbreviated in the text and is not linked. Rav Naḥman bar Yitzḥak objects from the Mishnah about lamps. -/
namespace Talmud.KindledCandlestickAndMoneyBed
open Catalog

def paragraph9 : List String := ["א\"ר", "זירא", "פמוט", "שהדליקו", "בו", "בשבת", "לדברי", "המתיר", "אסור", "לדברי", "האוסר", "מותר", "למימרא", "דרבי", "יהודה", "מוקצה", "מחמת", "מיאוס", "אית", "ליה", "מוקצה", "מחמת", "איסור", "לית", "ליה", "והתניא", "ר'", "יהודה", "אומר", "כל", "הנרות", "של", "מתכת", "מטלטלין", "חוץ", "מן", "הנר", "שהדליקו", "בו", "בשבת", "אלא", "אי", "איתמר", "הכי", "איתמר", "א\"ר", "זירא", "פמוט", "שהדליקו", "עליו", "בשבת", "ד\"ה", "אסור", "לא", "הדליקו", "עליו", "ד\"ה", "מותר:"]
def paragraph10 : List String := ["אמר", "רב", "יהודה", "א\"ר", "מטה", "שיחדה", "למעות", "אסור", "לטלטלה", "מיתיבי'", "רב", "נחמן", "בר", "יצחק", "מטלטלין", "נר", "חדש", "אבל", "לא", "ישן"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayMove (kindledOnShabbat metal : Bool) := metal && !kindledOnShabbat
abbrev bedMovable (designatedForMoney moneyOnIt : Bool) := !designatedForMoney && !moneyOnIt

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 4 = ["זירא", "פמוט", "שהדליקו", "בו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["דרבי", "יהודה", "מוקצה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 58).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 68).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 29).take 11 = ["כל", "הנרות", "של", "מתכת", "מטלטלין", "חוץ", "מן", "הנר", "שהדליקו", "בו", "בשבת"]) ∧
    (mayMove k true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 62).take 5 = ["מטה", "שיחדה", "למעות", "אסור", "לטלטלה"] ∧
     (words.drop 72).take 6 = ["מטלטלין", "נר", "חדש", "אבל", "לא", "ישן"]) ∧
    (bedMovable true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.KindledCandlestickAndMoneyBed
