import VerifiedTalmud.Catalog
/-! 8a:7. The first flag puts the main conception when the valleys are wrapped in grain, the second puts the late ones when they shout and sing. They put the main conception later, so the verse should have been written the other way round. Rabbi Elazar is taken as ben Shammua, who is paired with Rabbi Shimon in the mishna under discussion. -/
namespace Talmud.FlocksClothedAndValleysInGrain
open Catalog

def words : List String := ["בשלמא", "לר\"מ", "כדכתיב", "לבשו", "כרים", "הצאן", "בזמן", "שעמקים", "יעטפו", "בר", "ואיכא", "נמי", "יתרועעו", "אף", "ישירו", "אלא", "לרבי", "אלעזר", "ור\"ש", "איפכא", "מיבעי", "ליה", "לבשו", "כרים", "הצאן", "בזמן", "שיתרועעו", "אף", "ישירו", "ואיכא", "נמי", "דעמקים", "יעטפו", "בר"]

abbrev fitsVerseOrder (mainWhenGrainCovers lateWhenTheySing : Bool) := mainWhenGrainCovers && lateWhenTheySing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["לר\"מ"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 16).take 2 = ["לרבי", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 2 = ["ור\"ש", "איפכא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["לבשו", "כרים", "הצאן", "בזמן", "שעמקים", "יעטפו", "בר"]) ∧
    (fitsVerseOrder true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 3 = ["איפכא", "מיבעי", "ליה"]) ∧
    (fitsVerseOrder false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FlocksClothedAndValleysInGrain
