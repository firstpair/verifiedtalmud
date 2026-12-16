import VerifiedTalmud.Catalog
/-! 12b:1. Rav Ashi introduces the definition at the end of 12a. Answering when called is consistent with dozing, but the ability to give a reason would contradict this description. Even after establishing responsiveness and inability to reason, recall on prompting distinguishes the remaining cases. These are the signs described in the passage. -/
namespace Talmud.RavAshisTestForDozingBeforeTheFast
open Catalog

def words : List String := ["נים", "ולא", "נים", "תיר", "ולא", "תיר", "דקרו", "ליה", "ועני", "ולא", "ידע", "אהדורי", "סברא", "וכי", "מדכרי", "ליה", "מדכר"]

abbrev dozing925 (answers reasons recalls : Bool) := answers && !reasons && recalls

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["נים", "ולא", "נים"]) else
  false

theorem textualCase (reasons recalls : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 7 = ["דקרו", "ליה", "ועני", "ולא", "ידע", "אהדורי", "סברא"]) ∧
    (dozing925 true reasons recalls = true → reasons = false) := by
  refine ⟨by decide, ?_⟩
  cases reasons <;> cases recalls <;> decide

theorem consequence (recalls : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 4 = ["וכי", "מדכרי", "ליה", "מדכר"]) ∧
    (dozing925 true false recalls = true ↔ recalls = true) := by
  refine ⟨by decide, ?_⟩
  cases recalls <;> decide

end Talmud.RavAshisTestForDozingBeforeTheFast
