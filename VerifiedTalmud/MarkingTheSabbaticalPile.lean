import VerifiedTalmud.Catalog
/-! 34b:1–2. The first flag marks the pile, the second an explicit statement “from here to there”; for the Rabbis both are needed. The first flag marks figs hidden for Shabbat, the second tithing; once set aside for Shabbat they may not be eaten even afterwards until tithed. -/
namespace Talmud.MarkingTheSabbaticalPile
open Catalog

def paragraph1 : List String := ["ערב", "שבת", "בשביעית", "ואומר", "מכאן", "אני", "אוכל", "למחר", "וחכמים", "אומרים", "עד", "שירשום", "ויאמר", "מכאן", "ועד", "כאן:"]
def paragraph2 : List String := ["גמ׳", "תנן", "התם", "תינוקות", "שטמנו", "תאנים", "מערב", "שבת", "ושכחו", "ולא", "עשרו", "למוצאי", "שבת", "לא", "יאכלו", "אלא", "אם", "כן", "עשרו", "ותנן", "נמי", "המעביר", "תאנים", "בחצרו", "לקצות", "בניו", "ובני", "ביתו", "אוכלין", "מהן", "עראי", "ופטורים"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayEatTomorrow (marked statedRange : Bool) := marked && statedRange
abbrev mayEatAfterShabbat (hiddenForShabbat tithed : Bool) := !hiddenForShabbat || tithed

theorem textualCase (s : Bool) :
    ((words.drop 8).take 8 = ["וחכמים", "אומרים", "עד", "שירשום", "ויאמר", "מכאן", "ועד", "כאן:"]) ∧
    (mayEatTomorrow true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    ((words.drop 29).take 6 = ["לא", "יאכלו", "אלא", "אם", "כן", "עשרו"]) ∧
    (mayEatAfterShabbat true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MarkingTheSabbaticalPile
