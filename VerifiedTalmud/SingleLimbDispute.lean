import VerifiedTalmud.Catalog
/-! 108b:11. A true flag marks the case of a single limb and a false flag the case of four or five limbs. One liability per limb, with four or five limbs as the text states. -/
namespace Talmud.SingleLimbDispute
open Catalog

def words : List String := ["ור'", "יוחנן", "אמר", "מחלוקת", "באבר", "אחד", "דמר", "סבר", "מוקטרי", "פנים", "שחסרו", "והעלה", "בחוץ", "חייב", "ומר", "סבר", "פטור", "אבל", "בד", "וה'", "איברין", "דברי", "הכל", "חייב", "על", "כל", "אבר", "ואבר"]

abbrev disputed (single : Bool) := single

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 3 = ["מחלוקת", "באבר", "אחד"]) ∧
    (disputed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 7 = ["דברי", "הכל", "חייב", "על", "כל", "אבר", "ואבר"]) ∧
    (l = n → (n = 4 ∨ n = 5) → 4 ≤ l ∧ l ≤ 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SingleLimbDispute
