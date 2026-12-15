import VerifiedTalmud.Catalog
/-! 17b:8. The aligned explanation of Leviticus 27:8 counts means at payment for one who became rich and means at utterance for one who became poor. Only poverty at both stages passes neither wealth test. The model concerns valuations and does not set the amount. -/
namespace Talmud.WealthAtVowOrAtPayment
open Catalog

def words : List String := ["גמ׳", "עני", "והעשיר", "(ויקרא", "כז,", "ח)", "אשר", "תשיג", "יד", "הנודר", "עשיר", "והעני", "על", "פי", "אשר", "תשיג"]

abbrev fullValue (wealthyAtVow wealthyAtPayment : Bool) := wealthyAtVow || wealthyAtPayment

theorem textualCase  :
    ((words.drop 1).take 2 = ["עני", "והעשיר"] ∧
     (words.drop 10).take 2 = ["עשיר", "והעני"]) ∧
    (fullValue false true = true ∧ fullValue true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v p : Bool) :
    ((words.drop 6).take 4 = ["אשר", "תשיג", "יד", "הנודר"] ∧
     (words.drop 12).take 4 = ["על", "פי", "אשר", "תשיג"]) ∧
    (fullValue v p = false ↔ v = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

end Talmud.WealthAtVowOrAtPayment
