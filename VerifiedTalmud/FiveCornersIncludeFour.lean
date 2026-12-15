import VerifiedTalmud.Catalog
/-! 43b:3–4. The number is corners: five includes four, three does not. First flag: Rabbi Shimon’s view (ר״ש, taken as shimon-bar-yochai); second: the word אשר is read as teaching. He derives the five-cornered garment from אשר; the Rabbis learn nothing from it. -/
namespace Talmud.FiveCornersIncludeFour
open Catalog

def paragraph3 : List String := ["ומה", "ראית", "לרבות", "בעלת", "חמש", "ולהוציא", "בעלת", "שלש", "מרבה", "אני", "בעלת", "חמש", "שיש", "בכלל", "חמש", "ארבע", "ומוציא", "אני", "בעלת", "שלש", "שאין", "בכלל", "שלש", "ארבע"]
def paragraph4 : List String := ["ור\"ש", "מאשר", "נפקא", "ורבנן", "אשר", "לא", "משמע", "להו"]

def words : List String := paragraph3 ++ paragraph4
abbrev obligated (corners : Nat) : Bool := decide (4 ≤ corners)
abbrev fiveFromAsher (shimonView readsAsher : Bool) : Bool := shimonView && readsAsher

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 8 = ["מרבה", "אני", "בעלת", "חמש", "שיש", "בכלל", "חמש", "ארבע"]) ∧
    (obligated 5 = true ∧ obligated 3 = false ∧ obligated 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 5 = ["ורבנן", "אשר", "לא", "משמע", "להו"]) ∧
    (fiveFromAsher true true = true ∧ fiveFromAsher false a = false ∧ fiveFromAsher s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.FiveCornersIncludeFour
