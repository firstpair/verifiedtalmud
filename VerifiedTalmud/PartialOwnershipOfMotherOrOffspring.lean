import VerifiedTalmud.Catalog
/-! 2b:22. Measure the relevant owner’s shares in whole units of an arbitrary common subdivision. The aligned interpretation includes a share in either mother or fetus. Assume both allocations are feasible and use the same units. Only positivity of the total matters. -/
namespace Talmud.PartialOwnershipOfMotherOrOffspring
open Catalog

def words : List String := ["וחכמים", "אומרים", "כל", "זמן", "שיד", "עובד", "כוכבים", "באמצע", "פטורה", "מן", "הבכורה"]

abbrev exempt (mother fetus : Nat) := 0 < mother ∨ 0 < fetus

theorem textualCase (m f : Nat) :
    ((words.drop 2).take 9 = ["כל", "זמן", "שיד", "עובד", "כוכבים", "באמצע", "פטורה", "מן", "הבכורה"]) ∧
    (exempt m f ↔ 1 ≤ m + f) := by
  refine ⟨by decide, ?_⟩
  unfold exempt
  omega

theorem consequence (a b c d : Nat) :
    ((words.drop 0).take 8 = ["וחכמים", "אומרים", "כל", "זמן", "שיד", "עובד", "כוכבים", "באמצע"]) ∧
    (a+b = c+d → (exempt a b ↔ exempt c d)) := by
  refine ⟨by decide, ?_⟩
  unfold exempt
  omega

end Talmud.PartialOwnershipOfMotherOrOffspring
