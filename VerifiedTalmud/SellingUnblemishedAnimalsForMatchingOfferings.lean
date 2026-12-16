import VerifiedTalmud.Catalog
/-! 71b:2. Use natural numbers as offering types. Once the ordinary animals are dedicated to the same type, either possible origin yields that type. The two kinds being equal is necessary and sufficient for every candidate in this model to have the original designation. -/
namespace Talmud.SellingUnblemishedAnimalsForMatchingOfferings
open Catalog

def words : List String := ["נתערבו", "בחולין", "תמימים", "ימכרו", "החולין", "לצורכי", "אותו", "המין"]

abbrev aligned132 (original saleKind animalKind : Nat) := animalKind = original ∨ animalKind = saleKind

theorem textualCase (k a : Nat) :
    ((words.drop 0).take 3 = ["נתערבו", "בחולין", "תמימים"] ∧
     (words.drop 3).take 5 = ["ימכרו", "החולין", "לצורכי", "אותו", "המין"]) ∧
    (aligned132 k k a → a = k) := by
  refine ⟨by decide, ?_⟩
  unfold aligned132; omega

theorem consequence (k s : Nat) :
    ((words.drop 3).take 5 = ["ימכרו", "החולין", "לצורכי", "אותו", "המין"]) ∧
    ((∀ a, aligned132 k s a → a = k) ↔ s = k) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h => h s (Or.inr rfl), fun h a ha => ha.elim id (fun e => e.trans h)⟩

end Talmud.SellingUnblemishedAnimalsForMatchingOfferings
