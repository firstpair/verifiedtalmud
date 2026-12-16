import VerifiedTalmud.Catalog
/-! 31a:14. Index ingredients by natural numbers. One output label represents the resulting single color. The homily preserves each kind’s label in its account of formation. The comparison concerns distinctness of kinds. -/
namespace Talmud.DyerAndDistinctContributions
open Catalog

def words : List String := ["דבר", "אחר", "צבע", "נותן", "סמנין", "ליורה", "כולן", "עולין", "לצבע", "אחד", "ואילו", "הקב\"ה", "צר", "העובר", "במעי", "אשה", "כל", "אחת", "ואחת", "עולה", "למינו"]

abbrev dye446 (_input : Nat) := 0
abbrev distinct446 (input : Nat) := input

theorem textualCase (x y : Nat) :
    ((words.drop 2).take 8 = ["צבע", "נותן", "סמנין", "ליורה", "כולן", "עולין", "לצבע", "אחד"]) ∧
    (dye446 x = dye446 y) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (x y : Nat) :
    ((words.drop 10).take 11 = ["ואילו", "הקב\"ה", "צר", "העובר", "במעי", "אשה", "כל", "אחת", "ואחת", "עולה", "למינו"]) ∧
    (x ≠ y → distinct446 x ≠ distinct446 y ∧ dye446 x = dye446 y) := by
  refine ⟨by decide, ?_⟩
  simp [distinct446, dye446]

end Talmud.DyerAndDistinctContributions
