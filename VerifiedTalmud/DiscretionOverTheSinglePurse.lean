import VerifiedTalmud.Catalog
/-! 9a:1. Compare the express stipulation with reliance on the administrator’s discretion. Treat these as two sufficient grounds within this account. Assume the reliance he reports. The model concerns recipient selection only. -/
namespace Talmud.DiscretionOverTheSinglePurse
open Catalog

def words : List String := ["ואתני", "עלה", "איהו", "נמי", "עבד", "חד", "כיסא", "ואתני", "עלה", "רב", "אשי", "אמר", "אנא", "אתנויי", "נמי", "לא", "צריכנא", "דכל", "דקא", "אתי", "אדעתא", "דידי", "אתי", "ולמאן", "דבעינא", "יהיבנא", "ליה"]

abbrev authorized (stipulated entrusted : Bool) := stipulated || entrusted

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 9).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 5 = ["עבד", "חד", "כיסא", "ואתני", "עלה"] ∧
     (words.drop 12).take 5 = ["אנא", "אתנויי", "נמי", "לא", "צריכנא"]) ∧
    (authorized true e ≠ authorized false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 17).take 6 = ["דכל", "דקא", "אתי", "אדעתא", "דידי", "אתי"] ∧
     (words.drop 23).take 4 = ["ולמאן", "דבעינא", "יהיבנא", "ליה"]) ∧
    (authorized s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DiscretionOverTheSinglePurse
