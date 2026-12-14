import VerifiedTalmud.Catalog
/-! 56a:12–13. The flag records that the husband entitled her. The baraita reports such a case, which is why the paragraph ends with a difficulty for Shmuel. -/
namespace Talmud.YavamFeedsLikeHusband
open Catalog

def paragraph12 : List String := ["והאמר", "רב", "נחמן", "אמר", "שמואל", "כל", "שהבעל", "מאכיל", "יבם", "מאכיל", "אימא", "כל", "ביאה", "שהבעל", "מאכיל", "בה", "יבם", "מאכיל", "בה", "וכל", "ביאה", "שאין", "הבעל", "מאכיל", "בה", "אין", "היבם", "מאכיל", "בה"]
def paragraph13 : List String := ["מיתיבי", "בת", "ישראל", "פקחת", "שנתארסה", "לכהן", "פקח", "ולא", "הספיק", "לכונסה", "עד", "שנתחרש", "אינה", "אוכלת", "מת", "ונפלה", "לפני", "יבם", "חרש", "אוכלת", "ובזו", "יפה", "כח", "יבם", "מכח", "בעל", "בשלמא", "לרב", "מתרץ", "כדתריץ", "מעיקרא", "אלא", "לשמואל", "קשיא", "קשיא:"]

def words : List String := paragraph12 ++ paragraph13
abbrev yavamFeeds (husbandFeeds : Bool) := husbandFeeds

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 56).take 1 = ["לרב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["כל", "שהבעל", "מאכיל", "יבם", "מאכיל"]) ∧
    (yavamFeeds h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 6 = ["ובזו", "יפה", "כח", "יבם", "מכח", "בעל"]) ∧
    (¬ (yavamFeeds false = true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YavamFeedsLikeHusband
