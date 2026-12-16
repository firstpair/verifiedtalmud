import VerifiedTalmud.Catalog
/-! 1:11:8. Measure the kindled portion and total in common units. The preceding mishna gives the majority comparison for ordinary fuel, with charcoal receiving the gloss here. Use nonnegative units. Any amount requires a positive quantity. -/
namespace Talmud.AnyAmountInTheCharcoalGloss
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "אַף", "בְּפֵיחָמִין", "כָּל", "שֶׁהֵן."]

abbrev charcoal1178 (lit : Nat) := 0 < lit
abbrev majority1178 (lit total : Nat) := total < 2*lit

theorem textualCase (a t : Nat) :
    ((words.drop 0).take 6 = ["כֵּינִי", "מַתְנִיתָא.", "אַף", "בְּפֵיחָמִין", "כָּל", "שֶׁהֵן."]) ∧
    (charcoal1178 a ∧ ¬ majority1178 a t ↔ 1 ≤ a ∧ 2*a ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold charcoal1178 majority1178
  omega

theorem consequence (a t : Nat) :
    ((words.drop 2).take 4 = ["אַף", "בְּפֵיחָמִין", "כָּל", "שֶׁהֵן."]) ∧
    (majority1178 a t → charcoal1178 a) := by
  refine ⟨by decide, ?_⟩
  unfold majority1178 charcoal1178
  omega

end Talmud.AnyAmountInTheCharcoalGloss
