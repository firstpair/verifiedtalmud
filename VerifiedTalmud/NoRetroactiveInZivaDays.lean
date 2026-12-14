import VerifiedTalmud.Catalog
/-! 68b:2. The flag marks a sighting within the days of ziva. They differ exactly when one falls within those days and the other does not. The objection raised here depends on that difference. -/
namespace Talmud.NoRetroactiveInZivaDays
open Catalog

def words : List String := ["ומטמאה", "מעת", "לעת", "לימא", "תהוי", "תיובתא", "דרבא", "דאמר", "רבא", "לומר", "שאין", "האשה", "מטמאה", "מעת", "לעת", "בתוך", "ימי", "זיבתה"]

abbrev retroactive (inZivaDays : Bool) := !inZivaDays

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["דרבא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 8 = ["שאין", "האשה", "מטמאה", "מעת", "לעת", "בתוך", "ימי", "זיבתה"]) ∧
    (retroactive z = false ↔ z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ומטמאה", "מעת", "לעת"]) ∧
    (retroactive a ≠ retroactive b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoRetroactiveInZivaDays
