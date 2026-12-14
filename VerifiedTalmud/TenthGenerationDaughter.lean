import VerifiedTalmud.Catalog
/-! 78b:6. Count generations by whole numbers. The analogy with Ammonites and Moabites permits females. Compare by sex alone after the tenth generation. -/
namespace Talmud.TenthGenerationDaughter
open Catalog

def words : List String := ["גמ׳", "אמר", "ריש", "לקיש", "ממזרת", "לאחר", "עשרה", "דורות", "מותרת", "יליף", "עשירי", "עשירי", "מעמוני", "ומואבי", "מה", "להלן", "נקבות", "מותרות", "אף", "כאן", "נקבות", "מותרות"]

abbrev permitted (female : Bool) := female

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לקיש"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 5 = ["ממזרת", "לאחר", "עשרה", "דורות", "מותרת"]) ∧
    (10 < g → 11 ≤ g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 8 = ["מה", "להלן", "נקבות", "מותרות", "אף", "כאן", "נקבות", "מותרות"]) ∧
    (permitted a = permitted b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TenthGenerationDaughter
