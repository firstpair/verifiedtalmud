import VerifiedTalmud.Catalog
import VerifiedTalmud.LiquidMeasures
/-! 88b:8. The aligned reading identifies Rabbi Yirmeya as the recipient. In the question at 88b:6–7, the original half-log equals four eighths, independently of the missing amount. The praise follows the resolution. Compare the initial quantity with the amount missing, using the same units. -/
namespace Talmud.ThePraiseAfterTheLampQuestion
open Catalog

def words : List String := ["קרי", "עליה", "(תהלים", "מה,", "ה)", "והדרך", "צלח", "רכב", "על", "דבר", "אמת", "וענוה", "צדק"]

abbrev options1686 := Talmud.LiquidMeasures.options «rabbi-zerika»
abbrev answer1686 := Talmud.LiquidMeasures.refill «rabbi-yirmeyah»
def inPassage (p : Person) : Bool := [«rabbi-zerika»,«rabbi-yirmeyah»].contains p

theorem textualCase (a m : Nat) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 2 = ["קרי", "עליה"] ∧
     (words.drop 8).take 5 = ["על", "דבר", "אמת", "וענוה", "צדק"]) ∧
    (answer1686 a → options1686 m a ∧ a = 4) := by
  refine ⟨by decide, ?_⟩
  simp [answer1686, options1686,Talmud.LiquidMeasures.options,Talmud.LiquidMeasures.refill]
  grind

theorem consequence (m : Nat) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 8 = ["והדרך", "צלח", "רכב", "על", "דבר", "אמת", "וענוה", "צדק"]) ∧
    ((∀ a, options1686 m a ↔ answer1686 a) ↔ m = 4) := by
  refine ⟨by decide, ?_⟩
  simp [answer1686, options1686,Talmud.LiquidMeasures.options,Talmud.LiquidMeasures.refill]

end Talmud.ThePraiseAfterTheLampQuestion
