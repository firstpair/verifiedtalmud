import VerifiedTalmud.Catalog
/-! 83b:7. Rava’s distinction between the scope of the vow and the reason for the ruling. -/
namespace Talmud.GleaningAlternatives
open Catalog

def words : List String := ["רבא", "אמר", "לעולם", "בעל", "בכלל", "בריות", "הוא", "ומה", "טעם", "קאמר", "מה", "טעם", "אין", "יכול", "להפר", "מפני", "שיכולה", "ליהנות", "בלקט", "שכחה", "ופאה"]

def sources (p : Person) := if p = «rava» then words.drop 18 else []
theorem listOfGifts : sources «rava» = ["בלקט","שכחה","ופאה"] ∧ (sources «rava»).Nodup ∧
    (words.drop 3).take 4 = ["בעל","בכלל","בריות","הוא"] := by decide
theorem alternatives (x : String) : x ∈ sources «rava» ↔ x = "בלקט" ∨ x = "שכחה" ∨ x = "ופאה" := by
  rw [listOfGifts.1]; simp

end Talmud.GleaningAlternatives
