import VerifiedTalmud.Catalog
/-! 7a:9. In the preceding example one classifies the bent alley as open and the other requires a door for an open alley. Assigning both properties satisfies both demands. A second demand reversing the same determination is incompatible regardless of how the independent door question is resolved. -/
namespace Talmud.JointConsistencyOfTwoStringencies
open Catalog

def words : List String := ["אבל", "היכא", "דלא", "סתרי", "אהדדי", "עבדינן"]

abbrev compatible165 (a b : Bool → Bool → Prop) := ∃ x y, a x y ∧ b x y

theorem textualCase  :
    ((words.drop 0).take 6 = ["אבל", "היכא", "דלא", "סתרי", "אהדדי", "עבדינן"]) ∧
    (compatible165 (fun x _ => x = true) (fun x y => x = true → y = true)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨true,true,rfl,fun _ => rfl⟩

theorem consequence  :
    ((words.drop 2).take 3 = ["דלא", "סתרי", "אהדדי"]) ∧
    (¬ compatible165 (fun x _ => x = true) (fun x _ => x = false)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_, _, rfl, h⟩
  cases h

end Talmud.JointConsistencyOfTwoStringencies
