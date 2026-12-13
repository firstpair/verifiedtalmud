import VerifiedTalmud.Catalog
/-! 12a:18. In the model of the bull brought for transgression, only investiture by garments without anointing distinguishes Rabbi Meir’s extension from the Sages’ rule. A rule that distinguishes the anointed priest from the one invested by garments alone excludes Rabbi Meir’s account among these two proposals. -/
namespace Talmud.BullOfTheRobedPriest
open Catalog

def words : List String := ["אין", "בין", "משוח", "בשמן", "המשחה", "כו':", "מתניתין", "דלא", "כרבי", "מאיר", "דאי", "ר\"מ", "הא", "תניא", "מרובה", "בגדים", "מביא", "פר", "הבא", "על", "כל", "המצות", "דברי", "ר\"מ", "ולא", "הודו", "לו", "חכמים"]

def brings (meir anointed robed : Bool) := anointed || (meir && robed)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 14 = ["מרובה", "בגדים", "מביא", "פר", "הבא", "על", "כל", "המצות", "דברי", "ר\"מ", "ולא", "הודו", "לו", "חכמים"]) ∧
    (brings true a r ≠ brings false a r ↔ a = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["מתניתין", "דלא", "כרבי", "מאיר"] ∧
     (words.drop 10).take 4 = ["דאי", "ר\"מ", "הא", "תניא"]) ∧
    (brings m true false ≠ brings m false true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BullOfTheRobedPriest
