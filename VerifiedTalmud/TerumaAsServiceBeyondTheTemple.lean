import VerifiedTalmud.Catalog
/-! 73a:1. The first input denotes Temple service and the second eating teruma. Model only the equivalence made for this argument. Compare the expanded class with a baseline of Temple service alone. -/
namespace Talmud.TerumaAsServiceBeyondTheTemple
open Catalog

def words : List String := ["(במדבר", "יח,", "ז)", "עבודת", "מתנה", "אתן", "את", "כהונתכם", "והזר", "הקרב", "יומת", "עשו", "אכילת", "תרומה", "בגבולין", "כעבודת", "ביהמ\"ק:"]

abbrev classified (temple teruma : Bool) := temple || teruma

theorem textualCase (t : Bool) :
    ((words.drop 3).take 5 = ["עבודת", "מתנה", "אתן", "את", "כהונתכם"] ∧
     (words.drop 11).take 6 = ["עשו", "אכילת", "תרומה", "בגבולין", "כעבודת", "ביהמ\"ק:"]) ∧
    (classified false true = classified true false ∧ classified false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s t : Bool) :
    ((words.drop 11).take 6 = ["עשו", "אכילת", "תרומה", "בגבולין", "כעבודת", "ביהמ\"ק:"]) ∧
    (classified s t ≠ s ↔ s = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TerumaAsServiceBeyondTheTemple
