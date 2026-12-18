import VerifiedTalmud.Catalog
/-! 106b:1. The owner’s reply continues 106a:15. Represent the two kinds of miracles by ordered thresholds and test standing exactly at the lower threshold. The conclusion records a difficulty. This is a consistency test for the hypothetical reply. It does not assert a miracle occurred or resolve the shepherd’s liability. -/
namespace Talmud.TheLesserMiracleRemainsAnObjection
open Catalog

def words : List String := ["חזינא", "קשיא"]

abbrev worth1619 (standing threshold : Nat) := threshold ≤ standing

theorem textualCase (small great : Nat) :
    ((words.drop 0).take 2 = ["חזינא", "קשיא"]) ∧
    (small < great → worth1619 small small ∧ ¬ worth1619 small great) := by
  refine ⟨by decide, ?_⟩
  unfold worth1619
  omega

theorem consequence (s a b : Nat) :
    ((words.drop 0).take 2 = ["חזינא", "קשיא"]) ∧
    (worth1619 s a → ¬ worth1619 s b → a < b) := by
  refine ⟨by decide, ?_⟩
  unfold worth1619
  omega

end Talmud.TheLesserMiracleRemainsAnObjection
