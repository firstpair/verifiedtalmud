import VerifiedTalmud.Catalog
/-! 128a:9. The aligned explanation supplies the two assignments. Meir counts earlier preparation once food intent follows. Shimon rejects that sequence. Holding other requirements fixed, the model isolates prior preparation as the disputed feature. -/
namespace Talmud.PappaOnSusceptibilityBeforeIntent
open Catalog

def words : List String := ["רב", "פפא", "אמר", "בהכשר", "קודם", "מחשבה", "קמיפלגי"]

abbrev counts (meir earlier : Bool) := meir || !earlier

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["רב", "פפא", "אמר", "בהכשר", "קודם", "מחשבה", "קמיפלגי"]) ∧
    (counts true true = true ∧ counts false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 3 = ["בהכשר", "קודם", "מחשבה"]) ∧
    ((counts true e ≠ counts false e) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PappaOnSusceptibilityBeforeIntent
