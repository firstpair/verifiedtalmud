import VerifiedTalmud.Catalog
/-! 74b:8. Count only the stated repair, which supplies tying. Without a second practice this explanation leaves untying unaccounted for. Among the thread repair and the final practice of the ḥillazon catchers, coverage of both labors is equivalent to including the latter. The final attribution is alternative. -/
namespace Talmud.KnotsPairedExplanations
open Catalog

def words : List String := ["הקושר", "והמתיר:", "קשירה", "במשכן", "היכא", "הואי", "אמר", "רבא", "שכן", "קושרין", "ביתדות", "אהלים", "(קושרים)", "ההוא", "קושר", "על", "מנת", "להתיר", "הוא", "אלא", "אמר", "אביי", "שכן", "אורגי", "יריעות", "שנפסקה", "להן", "נימא", "קושרים", "אותה", "א\"ל", "רבא", "תרצת", "קושר", "מתיר", "מאי", "איכא", "למימר", "וכי", "תימא", "דאי", "מתרמי", "ליה", "תרי.", "חוטי", "קיטרי", "בהדי", "הדדי", "שרי", "חד", "וקטר", "חד", "השתא", "לפני", "מלך", "בשר", "ודם", "אין", "עושין", "כן", "לפני", "ממ\"ה", "הקב\"ה", "עושין", "אלא", "אמר", "רבא", "ואיתימא", "רבי", "עילאי", "שכן", "צדי", "חלזון", "קושרין", "ומתירין:"]

def covers (weavers hunters : Bool) := (weavers || hunters) && hunters

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 21).take 1 = ["אביי"]) else
  false

theorem textualCase (weavers : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 8 = ["שכן", "אורגי", "יריעות", "שנפסקה", "להן", "נימא", "קושרים", "אותה"] ∧
     (words.drop 32).take 6 = ["תרצת", "קושר", "מתיר", "מאי", "איכא", "למימר"]) ∧
    (covers weavers false = false) := by
  refine ⟨by decide, ?_⟩
  cases weavers <;> decide

theorem consequence (weavers hunters : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 70).take 5 = ["שכן", "צדי", "חלזון", "קושרין", "ומתירין:"]) ∧
    (covers weavers hunters = true ↔ hunters = true) := by
  refine ⟨by decide, ?_⟩
  cases weavers <;> cases hunters <;> decide

end Talmud.KnotsPairedExplanations
