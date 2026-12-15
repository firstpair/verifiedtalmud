import VerifiedTalmud.Catalog
/-! 111b:11–13. The first flag marks the Land of Israel, the second the future. Rabbi Hiyya bar Yosef reads “abundant grain” as cakes and fine wool garments growing from the ground. To show that a wheat kernel may grow as large as an ox’s two kidneys, the Sages recall a turnip in which a fox made its nest and which still weighed sixty litra by the litra of Tzippori. -/
namespace Talmud.TurnipOfSixtyLitra
open Catalog

def paragraph11 : List String := ["וא\"ר", "חייא", "בר", "יוסף", "עתידה", "א\"י", "שתוציא", "גלוסקאות", "וכלי", "מילת", "שנאמר", "(תהלים", "עב,", "טז)", "יהי", "פסת", "בר", "בארץ"]
def paragraph12 : List String := ["ת\"ר", "יהי", "פסת", "בר", "בארץ", "בראש", "הרים", "אמרו", "עתידה", "חטה", "שתתמר", "כדקל", "ועולה", "בראש", "הרים", "ושמא", "תאמר", "יש", "צער", "לקוצרה", "תלמוד", "לומר", "(תהלים", "עב,", "טז)", "ירעש", "כלבנון", "פריו", "הקב\"ה", "מביא", "רוח", "מבית", "גנזיו", "ומנשבה", "עליה", "ומשרה", "את", "סלתה", "ואדם", "יוצא", "לשדה", "ומביא", "מלא", "פיסת", "ידו", "וממנה", "פרנסתו", "ופרנסת", "אנשי", "ביתו"]
def paragraph13 : List String := ["(דברים", "לב,", "יד)", "עם", "חלב", "כליות", "חטה", "אמרו", "עתידה", "חטה", "שתהא", "כשתי", "כליות", "של", "שור", "הגדול", "ואל", "תתמה", "שהרי", "שועל", "קינן", "בלפת", "ושקלוהו", "ומצאו", "בו", "ששים", "ליטרין", "בליטרא", "של", "צפורי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev futureProduce (eretzYisrael future : Bool) : List String := if eretzYisrael && future then ["cakes", "fine wool garments"] else []
abbrev turnipLitra : Nat := 60

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 1).take 3 = ["חייא", "בר", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 4).take 6 = ["עתידה", "א\"י", "שתוציא", "גלוסקאות", "וכלי", "מילת"]) ∧
    ((futureProduce true true).length = 2 ∧ futureProduce true false = []) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 91).take 7 = ["ומצאו", "בו", "ששים", "ליטרין", "בליטרא", "של", "צפורי"]) ∧
    (turnipLitra = 60 ∧ turnipLitra > 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TurnipOfSixtyLitra
