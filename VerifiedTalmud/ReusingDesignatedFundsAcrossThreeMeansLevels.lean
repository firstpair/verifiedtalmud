import VerifiedTalmud.Catalog
/-! 27b:18–21. Assume designated funds cover the original cost. Compare the bird and flour costs under the explicit permission to reuse funds. Assume nondecreasing costs for flour, birds and livestock and no intervening expenditure. -/
namespace Talmud.ReusingDesignatedFundsAcrossThreeMeansLevels
open Catalog

def paragraph18 : List String := ["לכן", "נאמר", "מחטאתו", "על", "חטאתו"]
def paragraph19 : List String := ["ואיצטריך", "למכתב", "מחטאתו", "גבי", "כשבה", "או", "שעירה", "ואיצטריך", "למכתב", "גבי", "עוף", "דאי", "כתיב", "קרא", "גבי", "הקדש", "כשבה", "או", "שעירה", "ה\"א", "הפריש", "כשבה", "כי", "מיעני", "מהלין", "מעות", "נחלינון", "על", "עוף", "דנייתי", "עוף", "דכשבה", "ועוף", "תרוייהו", "מיני", "דמים", "נינהו"]
def paragraph20 : List String := ["אבל", "עשירית", "האיפה", "דלאו", "מיני", "דדמים", "נינהו", "אי", "לא", "כתיב", "קרא", "מחטאתו", "גבי", "עוף", "ה\"א", "כי", "מפריש", "מעות", "לקינו", "ומיעני", "לא", "מייתי", "עשירית", "האיפה", "דלאו", "מיני", "דדמים", "הוא", "אלא", "מייתי", "עשירית", "האיפה", "מן", "ביתיה", "והלין", "מעות", "דאפריש", "יפלו", "לנדבה", "אהכי", "הדר", "כתיב", "קרא", "מחטאתו", "גבי", "עוף", "למימרא", "דמהקדש", "דעוף", "נמי", "מייתי", "עשירית", "האיפה"]
def paragraph21 : List String := ["וה\"ק", "כי", "מפריש", "לעשירית", "האיפה", "ואדמייתי", "העשיר", "נוסיף", "עליהון", "ונייתי", "עוף", "העשיר", "נוסיף", "עליהון", "ונייתי", "כשבה", "או", "שעירה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev supplement (oldCost newCost : Nat) := newCost - oldCost

theorem textualCase (b f : Nat) :
    ((words.drop 36).take 6 = ["דכשבה", "ועוף", "תרוייהו", "מיני", "דמים", "נינהו"] ∧
     (words.drop 89).take 6 = ["דמהקדש", "דעוף", "נמי", "מייתי", "עשירית", "האיפה"]) ∧
    (f ≤ b → supplement b f = 0) := by
  refine ⟨by decide, ?_⟩
  unfold supplement
  omega

theorem consequence (f b a : Nat) :
    ((words.drop 102).take 11 = ["נוסיף", "עליהון", "ונייתי", "עוף", "העשיר", "נוסיף", "עליהון", "ונייתי", "כשבה", "או", "שעירה"]) ∧
    (f ≤ b → b ≤ a → supplement f b + supplement b a = supplement f a) := by
  refine ⟨by decide, ?_⟩
  unfold supplement
  omega

end Talmud.ReusingDesignatedFundsAcrossThreeMeansLevels
