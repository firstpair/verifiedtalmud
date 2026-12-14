import VerifiedTalmud.Catalog
/-! 95b:9–12. The baraita permits the bread once the oven is heated again. Rav Ashi’s answer places that ruling in a metal oven. Rabba bar Ahilai, who forbade the bread for ever, has no catalog entry. The pots are earthenware, where heating does not help. -/
namespace Talmud.OvenSmearedWithFat
open Catalog

def paragraph9 : List String := ["ההוא", "תנורא", "דאטחו", "בה", "טיחייא", "אסרה", "רבה", "בר", "אהיליי", "למיכלה", "לריפתא", "לעולם", "ואפי'", "במילחא", "דילמא", "אתי", "למיכלה", "בכותחא"]
def paragraph10 : List String := ["מיתיבי", "אין", "לשין", "את", "העיסה", "בחלב", "ואם", "לש", "כל", "הפת", "כולה", "אסורה", "מפני", "הרגל", "עבירה"]
def paragraph11 : List String := ["כיוצא", "בו", "אין", "טשין", "את", "התנור", "באליה", "ואם", "טש", "כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור", "תיובתא", "דרבה", "בר", "אהיליי", "תיובתא"]
def paragraph12 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "וכי", "מאחר", "דאיתותב", "רבה", "בר", "אהיליי", "אמאי", "אמר", "רב", "קדירות", "בפסח", "ישברו", "אמר", "ליה", "רב", "מוקי", "לה", "ההיא", "בשל", "מתכת"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev stillForbidden (metal reheated : Bool) := !(metal && reheated)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 58).take 2 = ["לרב", "אשי"]) else
  if p = «rav» then decide ((words.drop 67).take 3 = ["אמר", "רב", "קדירות"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 42).take 8 = ["כל", "הפת", "כולה", "אסורה", "עד", "שיסיק", "את", "התנור"]) ∧
    (stillForbidden true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 69).take 3 = ["קדירות", "בפסח", "ישברו"]) ∧
    (stillForbidden false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.OvenSmearedWithFat
