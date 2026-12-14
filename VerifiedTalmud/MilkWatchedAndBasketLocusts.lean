import VerifiedTalmud.Catalog
/-! 39b:12–13. The first flag marks milk milked by a gentile, the second that a Jew watched. It is permitted when a Jew watched. The first flag marks locusts from a seller’s basket, the second Rabbi Yosei’s view. He forbids those from the basket, which may have been sprinkled with wine, and permits those from the storeroom. -/
namespace Talmud.MilkWatchedAndBasketLocusts
open Catalog

def paragraph12 : List String := ["מתני׳", "ואלו", "מותרין", "באכילה", "חלב", "שחלבו", "עובד", "כוכבים", "וישראל", "רואהו", "והדבש", "והדבדבניות", "אע\"פ", "שמנטפין", "אין", "בהן", "משום", "הכשר", "משקה", "וכבשין", "שאין", "דרכן", "לתת", "לתוכן", "יין", "וחומץ", "וטרית", "שאינה", "טרופה", "וציר", "שיש", "בה", "דגה", "ועלה", "של", "חילתית", "וזיתי", "גלוסקאות", "המגולגלין"]
def paragraph13 : List String := ["ר'", "יוסי", "אומר", "השלחין", "אסורין", "החגבים", "הבאים", "מן", "הסלולה", "אסורין", "מן", "ההפתק", "מותרין", "וכן", "לתרומה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev milkPermitted (gentileMilked jewWatched : Bool) := !gentileMilked || jewWatched
abbrev locustsPermitted (fromBasket yoseiView : Bool) := !(fromBasket && yoseiView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 39).take 4 = ["ר'", "יוסי", "אומר", "השלחין"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 4).take 6 = ["חלב", "שחלבו", "עובד", "כוכבים", "וישראל", "רואהו"]) ∧
    (milkPermitted true true = true ∧ milkPermitted true false = false ∧ milkPermitted false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 44).take 5 = ["החגבים", "הבאים", "מן", "הסלולה", "אסורין"]) ∧
    (locustsPermitted true true = false ∧ locustsPermitted false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.MilkWatchedAndBasketLocusts
