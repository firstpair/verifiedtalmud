import VerifiedTalmud.Catalog
/-! 56b:17. The flags record the two features of the creature. Let p of the seven seas have received ashes so far. Each sea is counted once. -/
namespace Talmud.BronzeMouthIronClaws
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן", "פיו", "של", "נחושת", "וצפורניו", "של", "ברזל", "כי", "הוה", "קא", "מיית", "אמר", "להו", "ליקליוה", "לההוא", "גברא", "ולבדרי", "לקיטמיה", "אשב", "ימי", "דלא", "לשכחיה", "אלהא", "דיהודאי", "ולוקמיה", "בדינא"]

abbrev tradition (bronzeMouth ironClaws : Bool) := bronzeMouth && ironClaws

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 6 = ["פיו", "של", "נחושת", "וצפורניו", "של", "ברזל"]) ∧
    (tradition a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s p : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 4 = ["ולבדרי", "לקיטמיה", "אשב", "ימי"]) ∧
    (s = 7 → p ≤ s → (s - p) + p = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BronzeMouthIronClaws
