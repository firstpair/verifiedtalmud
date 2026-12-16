import VerifiedTalmud.Catalog
/-! 38b:1. Rav Sheshet begins at the end of 38a. Rabbi Oshaya likewise includes Shabbat itself. Take the reported return as evidence for that extension only in the absence of an objection. The kettle was returned in his presence without comment. The report supports the inference while providing a counterexample to equating evidence with a spoken permission. -/
namespace Talmud.TheKettleReturnedUpstairs
open Catalog

def words : List String := ["מחזירין", "אפילו", "בשבת", "ואף", "ר'", "אושעיא", "סבר", "אף", "מחזירין", "אפי'", "בשבת", "דא\"ר", "אושעיא", "פעם", "אחת", "היינו", "עומדים", "לעילא", "מר'", "חייא", "רבה", "והעלנו", "לו", "קומקמוס", "של", "חמין", "מדיוטא", "התחתונה", "לדיוטא", "העליונה", "ומזגנו", "לו", "את", "הכוס", "והחזרנוהו", "למקומו", "ולא", "אמר", "לנו", "דבר"]

abbrev support840 (returned objected : Bool) := returned && !objected
abbrev evidence840 (returned objected spoken : Bool) := support840 returned objected || spoken

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["מחזירין", "אפילו", "בשבת"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 5).take 1 = ["אושעיא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 19).take 2 = ["חייא", "רבה"]) else
  false

theorem textualCase (objected : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 11 = ["מחזירין", "אפילו", "בשבת", "ואף", "ר'", "אושעיא", "סבר", "אף", "מחזירין", "אפי'", "בשבת"]) ∧
    (support840 true objected = true ↔ objected = false) := by
  refine ⟨by decide, ?_⟩
  cases objected <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 34).take 6 = ["והחזרנוהו", "למקומו", "ולא", "אמר", "לנו", "דבר"]) ∧
    (evidence840 true false false = true ∧ ¬ (∀ r o s, evidence840 r o s = true → s = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => Bool.noConfusion (h true false false rfl)⟩

end Talmud.TheKettleReturnedUpstairs
